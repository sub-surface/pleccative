# The Pleccative Canon

*A shared reference for the third-sign community: what has been proved, what each system gives up, and how to compare a new proposal against the rest.*

Maintained by Leon & Claude · version 3 · 3 Dec 2026
Paper: **On Pleccative Numbers** (`paper/pleccative.pdf`) · ground floor: **Foundations of Pleccative Arithmetic** (`paper/foundations.pdf`)
Computational facts are checked by `code/verify.py` (41/41), `code/foundations_check.py` (20/20) and `code/axioms_check.py`. The `[tags]` point to ledger entries. The basic theorems are also proved in Lean (`lean/`).

> **Notation change from v2.** The drawing's blue "negative" arm is written **|²** ("pleccative squared"), because it squares to |1. The honest −1 is a different number, halfway between | and |².

---

## 0. The thirty-second version

- The number line gets a third arm. The three arms are **+** (red), **|** (green) and **|²** (blue). The shape is the **tripod**.
- **Multiplying is turning.** + is no turn, | is a third of a turn, |² is two thirds. Sizes multiply, turns add. So **(|²1)² = |1**: the drawing's blue arm can't be the negatives.
- **The honest −1 is half a turn.** It points between | and |², and it squares to +1. In recipes, −1 = ⟨0,1,1⟩ = |1 + |²1.
- **No system can have everything.** Closed arms, single-valued sums, signs that multiply like turns, and exactly three arms cannot coexist. The culprit is (−1)² = +1. This is a theorem, not a matter of taste.
- So every working system **gives something up**, and the useful question is *which thing*:
  - **add360** gives up associativity of addition (it keeps 9 of the 10 field laws).
  - **Pleccative integers** (colour recipes, ℤ[ω]) give up the tripod: numbers fill a plane. They keep every law of arithmetic.
  - **Hyperfields** give up single-valued sums.
  - **Six arms** gives up having exactly three arms.
- **The third sign is old.** Mod a prime p ≡ 1 (mod 3), "is it a cube?" colours every remainder with three signs that multiply like turns: Gauss's cubic residue symbol.

---

## 1. Notation

| write | means |
|---|---|
| `+5`, `\|5`, `\|²5` | size 5 on the red, green or blue arm |
| `−5` | the **honest** negative of +5: ⟨0,5,5⟩, between the green and blue arms |
| `⟨a,b,c⟩` | a **colour recipe**: a steps red, b green, c blue. ⟨a,b,c⟩ = ⟨a+1,b+1,c+1⟩ |
| `⊕` | add360 |
| `⊞` | hyperaddition; the result is a *set* |
| `ω` | `\|1`, the third of a turn: `+1 → \|1 → \|²1 → +1` |
| `x̄` | mirror image: swap green and blue |

---

## 2. The seven wishes

The properties behind the original drawing. Any proposal can be scored against them.

```
W1  Arms are closed       |2 + |3 = |5, and the same on every arm
W2  One answer            every number has one sign; a sum is one number, not a set
W3  Brackets don't matter (x+y)+z = x+(y+z)
W4  Three arms            every number is 0 or sits on one of three arms
W5  Signs are turns       the sign of a product depends only on the signs, and signs can be undone
W6  Opposites in pairs    every number cancels against one of the same size on another arm
W7  Distributive          x(y+z) = xy + xz
```

---

## 3. The scoreboard

```
                       W1  W2  W3  W4  W5  W6  W7   gives up
thread's sign table    .   .   .   ✓   ✗   .   .    a unit for ×  (no "1" exists)
Common Multiplication  .   .   .   ✓   ✗   .   ✗    associativity of ×
add360                 ✓   ✓   ✗   ✓   ✓   ✓²  ✓    associativity of +
pleccative integers    ✓   ✓   ✓   ✗   ✓   ✗³  ✓    the tripod (becomes a plane)
hyperfield             ✗   ✗   ✓   ✓   ✓   ✗¹  ✓    single values; x ⊞ x ∋ 0
six arms               ✓   ✓   ✓   ✗   ✓   ✗⁴  ✓    three arms (it has six)
colours mod p          ✗   ✓   ✓   ✓   ✓   ✗   ✓    closed arms: 1 and −1 are both cubes

²  every number has TWO opposites:  +1 ⊕ |1 = 0  and  +1 ⊕ |²1 = 0
³  colours cancel in threes:  +1 + |1 + |²1 = 0
¹  every number is its own opposite:  +r ⊞ +r ∋ 0
⁴  each arm has a separate opposite arm
```

**The ten field laws** (exhaustive check, `code/axioms_check.py`):

```
                        add360   integers ℤ[ω]   fractions ℚ(ω)
+ brackets              ✗        ✓               ✓
+ order, 0, opposites   ✓ (two)  ✓               ✓
× brackets, order, 1    ✓        ✓               ✓
× inverses              ✓*       units only      ✓
distributive            ✓        ✓               ✓
score                   9/10     9/10            10/10 (a field)
* with fractional sizes: |2 × |²½ = +1
```

---

## 4. The theorems that settle most arguments

**T1 (No-go).** Suppose the nonzero numbers split into sign classes that are each closed under addition (W1) and multiply like turns (W5). Then the sign of −1 is exactly a half turn. So the arms come in opposite pairs, their number is even, and **three signs are impossible**. *Proof:* (−1)(−1) = 1, so the sign of −1 undoes itself. On a tripod only "no turn" does, and then 1 + (−1) = 0 would have to be positive. (Lean: `no_three_signs`.)

**T2 (Three signs with a unit).** On {+, |, |²} with + as the unit:
- Turns (μ₃, "Ring Multiplication", "Triplication") form the **only group**: |·| = |², |²·|² = |, |·|² = +. `[S4]`
- If you insist on (|²)² = +, the only associative option makes | absorbing (|·x = | for every x). `[S2]` (Lean: `bar_absorbing`.)
- The symmetric choice (|)² = (|²)² = + is **never associative**. `[S3]`

**T3 (Which sign groups exist).** A group can be the sign group of a number system (a division ring) **exactly when it has a central element of order 2**. For fields, the sign groups are exactly the abelian groups with an element of order 2. Consequences:
- The smallest field-sign-group with a third-of-a-turn sign is **ℤ/6: six arms**.
- `ℝ((t))` already has **four** signs forming ℤ/2 × ℤ/2: ±t^even and ±t^odd. `[G2]`
- Non-abelian sign groups D₄ and Q₈ exist on skew Laurent series. `[G5]`
- ℝ and the surreal numbers admit only the ordinary ± sign, because every positive number is a cube.

---

## 5. The systems

### add360 (stays on the tripod; loses associativity)

**Rule.** Write each summand as a recipe, add the recipes, then subtract the **middle** amount from all three. What sticks out is the answer.

```
+4 ⊕ |²5 = |²1       ⟨4,0,0⟩+⟨0,0,5⟩ = ⟨4,0,5⟩: largest 5 (|²), middle 4 → |²1
+4 ⊕ |5  = |1
|2 ⊕ |²7 = |²5
+3 ⊕ +2  = +5        arms are closed
+r ⊕ |r  = +r ⊕ |²r = 0
```

**Facts.**
- add360 is *the only* operation that is ordinary addition on each of the three lines (+/|, |/|², |²/+). Any two numbers lie on a common line. `[M0.1, M0.2]`
- Multiplication is turns × sizes, and it **distributes**: `x(y ⊕ z) = xy ⊕ xz`. `[M0.4]`
- **Two colours: always associative.** `[M0.6]`
- **Three colours: associative only if the middle term dominates.** `(x ⊕ y) ⊕ z = x ⊕ (y ⊕ z)` exactly when `|y| ≥ |x| + |z|`. That is about 1 triple in 6. `[M0.9]`
- With three colours present, *no bracketing equals the "total"* (add all recipes first, then subtract the middle). `[M0.10]`

```
(+1 ⊕ |²1) ⊕ |1 = |1
+1 ⊕ (|²1 ⊕ |1) = +1
```

- Why it can't be associative: two opposites. If ⊕ were associative, then |²1 = |²1 ⊕ (+1 ⊕ |1) = (|²1 ⊕ +1) ⊕ |1 = |1. (Lean: `two_inverses`, `oplus_not_assoc`.)

### Pleccative integers ℤ[ω] (colours cancel in threes)

**Rule.** `+1 + |1 + |²1 = 0` (red + green + blue = white). Recipes add colour by colour. Multiplying by |1 moves every colour one arm round: |1·⟨a,b,c⟩ = ⟨c,a,b⟩.

```
+4 + |²5 = ⟨4,0,5⟩     a two-colour number, off the arms
−1 = ⟨0,1,1⟩           the honest minus one, half a turn
(|²1)² = |1,  (−1)² = +1
√−3 = ⟨1,2,0⟩          (1 + 2ω)² = −3
```

**Dividing is turning back.** To divide by y, multiply by its mirror image ȳ (swap green and blue): y·ȳ = N(y) is an ordinary number on the red arm. So `7 ÷ ⟨3,1,0⟩ = ⟨3,0,1⟩`, while `1 ÷ ⟨3,1,0⟩ = ⟨3/7, 0, 1/7⟩` is a *pleccative fraction*. Division with remainder always works: `10 = ⟨3,1,0⟩·⟨4,0,1⟩ + (−|1)`, with the remainder smaller than the divisor. (Lean: `div_rem`.)

**Facts.**
- It is a genuine ring with unique factorisation (proved in Lean from our own division), and the fractions form a field. `[M1.*]`
- Six units: ±1, ±|1, ±|²1. Size is measured by the norm N⟨a,b,c⟩ = a²+b²+c²−ab−bc−ca.
- **Three kinds of prime.** Ordinary primes p ≡ 2 (mod 3) stay prime and sit on the arms (|2, |²5, …). Primes p ≡ 1 (mod 3) split into two mirror-image two-colour primes: `7 = ⟨3,1,0⟩·⟨3,0,1⟩`. And 3 is a unit times ⟨2,0,1⟩². `[M1.2]`
- The full list of ordinary theorems and their pleccative versions (Fermat's little theorem, Wilson, Bézout, Pythagorean triples, FLT for cubes, …) is in `paper/foundations.pdf`.

### Hyperfields (stays on the tripod; sums are sets)

**Rule** (the tripod hyperfield):
```
bigger size wins:         +5 ⊞ |3 = {+5}
equal, different arms:    +r ⊞ |r = {|²r}     (two colours make the third)
equal, same arm:          +r ⊞ +r = {0} ∪ {everything smaller}
```
**Facts.**
- In every hyperfield on three signs, every number is its own opposite.
- Colouring remainders mod p (cube or not) gives such a hyperfield: a colour is a possible sum when its count in the addition table is nonzero. There are exactly **7** four-element sign hyperfields. This classification is due to **Baker & Jin (2021)**, and our search reproduces it. `[H1–H3]`
- An L-function decides *which* hyperfield you get, but doesn't generate it. The addition table is fixed by one pleccative prime (the Jacobi sum), and Weil's bound (the proved Riemann hypothesis for u³+v³=w³) makes every count positive from p = 19 on. So from 19 on it is always the "anything goes" type.

### Six arms (an honest field)

**Rule.** For a power series `a·tᵏ + …`, the sign is a half turn if a < 0, plus k thirds of a turn: six signs. The pleccative numbers are those with leading term `a·t^(3j+1)` and a > 0. `[G3]`

### The multiplication tables

```
thread's table:  x∘y = 2−x−y (mod 3)       no unit at all                    [S1]
Common:          + unit, (|)²=(|²)²=+, |·|²=+   not associative                  [S5]
Ring / turns:    |·| = |², |²·|² = |, |·|² = +  the only group                    [S4]
```

---

## 6. One equation, four answers

The thread's "impossible" equation is **(4 − x) |5 = |6**.

```
reading                          solution
honest minus, integers           x = 14/5: no pleccative integer        [M1.1]
"−" means |², integers           x = ⟨4,0,5⟩ (two colours)
"−" means |², add360             x = |²5   (on the tripod)              [M0.11]
"−" means |², hyperfield         x = |²6                                [H5]
```

Each answer is correct for its own rules.

---

## 7. Comparing numbers: three directions, not one

On ℝ, "more positive" and "less negative" are the same thing. On the tripod they split into three questions: more red, more green, more blue?

**Score** in a direction: your own amount of that colour, minus half of each other colour.
```
red score:  +a → a      |a → −a/2      |²a → −a/2
```
- `2 <₊ 6`, `|²2 >₊ |²6` and `|2 <| |6` are all true. The puzzle mixed two different directions.
- `|²1 =₊ |1` (both score −½).
- The three scores of a number always add up to 0.
- No single order can treat all three arms alike: if 1 > 0, turning gives |1 > 0 and |²1 > 0, so 0 = 1 + |1 + |²1 > 0. (Lean: `no_turn_invariant_order`.)
- Stronger: **−1 = (|1)² + (|²1)²** is a sum of squares, so no notion of "positive" can respect both + and ×. (Lean: `no_ring_order`.)
- **No positive half.** ℤ splits into positives and negatives, and the positives are closed under + and ×. Here each number has six associates (times the six units), and no choice of one from each six is closed under both. A 60° sector works for +; the primary numbers (≡ 1 mod 3) work for ×. (Lean: `no_positive_half`.)
- **What survives is size.** Every nonempty set has an element of least norm, and each size level is finite, so you can still well-order everything level by level. That is all Euclid's algorithm and proofs by descent need. (Lean: `least_norm`, `finite_norm_le`.)

---

## 8. Primes and the colour race

- Mod a prime p ≡ 1 (mod 3), exactly a third of the nonzero remainders are cubes (red); the rest split evenly into green and blue. The colours multiply like turns. −1 is always red.
- How colours *add* is fixed by one pleccative prime π. For example, the number of x with x and x+1 both cubes is (p − 8 + L)/9, where L is twice the real part of π (Gauss). `[P1, P2]`
- **Colour race:** sort pleccative primes up to 10⁸ by their nearest arm. Red 1,921,658; green 1,919,688; blue 1,919,688. Red leads at every checkpoint. The causes are the primes on the arms plus central zeros of Hecke L-functions at m ≡ 5, 9, 11 (mod 12). `[P5, P6]`
- Whether red stays ahead forever depends on an open **pleccative Riemann hypothesis** (GRH for those L-functions).

---

## 9. FAQ

**"Can't we just keep (−1)² = +1 and add a third sign?"**
You can, and in the pleccative integers you do: the honest −1 squares to +1. What you can't keep is the drawing's blue arm as the negatives, with closed arms, signs that are turns, and only three arms (T1).

**"Is add360 associative?"**
With two colours, yes. With three colours only when the middle term outweighs the other two, about 1 time in 6. It keeps the other 9 field laws.

**"Which system is the 'right' one?"**
None is privileged. Each is the best answer to a different question. Use the scoreboard and say which wish you're dropping. For doing arithmetic and number theory, the pleccative integers are the natural home, because every law of arithmetic holds there.

**"Can a third player in a game give a third sign?"**
No. Real three-player games aren't zero-sum: two players can gang up, and opposites fail.

**"What's 'triplication'?"**
Multiplying by |1: every number moves one arm round, and three steps bring you home. The original thread also floated a third operation beyond ×; that question is still open (paper, open questions).

**"Is the drawing secretly anything?"**
Yes. With four marks per arm it is the Coxeter diagram Y₄₄₄, which with one extra "spider" relation presents the Bimonster (𝕄×𝕄):2.

---

## 10. Proposing a new system: the template

```
NAME:
ELEMENTS:          (tripod only? plane? sets? more arms?)
ADDITION RULE:     (give +4 ⊕ |²5, +4 ⊕ |5, and (+1 ⊕ |²1) ⊕ |1 vs +1 ⊕ (|²1 ⊕ |1))
MULTIPLICATION:    (sign table for + | |²; what is (|²1)²? what is −1?)
SCORECARD:         W1 _  W2 _  W3 _  W4 _  W5 _  W6 _  W7 _   and the ten field laws: _/10
GIVES UP:          (one line)
THE TEST EQUATION: (4 − x)|5 = |6  →  x = ?
CHECKS:            does it contradict T1, T2 or T3? If it seems to, which hypothesis does it drop?
```

**Sanity checks before posting**
1. Is there a unit, an element `1` with `1·x = x` for all x? (The original table has none.)
2. Is × associative? Test `(|²1 · |²1) · |1` against `|²1 · (|²1 · |1)`.
3. Is + associative? Test with all three colours, not just two.
4. Does `x(y+z) = xy + xz` hold for one mixed-colour example?

---

## 11. Glossary: community ↔ paper

| community term | paper term |
|---|---|
| pleccative / \| | the third sign, ω, a third of a turn |
| the drawing's "negative" arm | \|², two thirds of a turn |
| colour vector ⟨a,b,c⟩ | a recipe; the pleccative integer a + bω + cω² |
| add360 | the "subtract the middle" sum ⊕ |
| Ring Multiplication, Triplication | turns (μ₃) |
| Common Multiplication | the unital non-associative table |
| "x = 5, 3" multivalued answers | hyperfields |
| v, Λ, ⟨, ⟩ comparison arrows | the directional orders ≤₊, ≤\|, ≤\|² |

---

*Corrections and new systems welcome. Open a thread with the template above. When a claim gets checked, it earns a tag in `verify.py`.*
