# Community work

Write-ups by people on the server, what each one contributes, and how it connects to the rest of this repo.
The PDFs themselves are not stored here until their authors say they're happy for them to be; ask on the server.

To add yours, open a pull request or an issue with a row below, a short summary and a link to where the doc lives.

## Working documents

- [`identities.typ`](identities.typ): identities, inverses, anticombination, negation, injectivity and the maps
  that respect the operations, on the Arms and in the Plane. From the voice chats; checks in
  `code/identities_check.py` (I1–I14).

## Index

| Doc | Author(s) | System | Highlights |
|---|---|---|---|
| *Pleccative Mathematics* (22 pp) | Olivia Maxwell | Arms | Flat sum `[x₁,…,xₙ]`; trilemma; bracket gap; ray-pool equation solving; flat polynomials; 3-ray Fourier matrix; damped wave E(\|r); Mandelbrot; dimension; 14 problems, 17 Q&As |
| *An attempt to formalize fundamental operations* (4 pp) | kurbusmax (proofreading and TikZ: clanker) | Arms | Clean reference for +, −, ×, ÷, powers and roots; `x\|y` as `x + \|y` |
| *Pleccatives as triples* (2 pp) | whiteboard, author not named | Plane | Triples ℕ³ with ⟨1,1,1⟩ ~ 0 form a group, and it is the Plane; "the arm called − is a direction, not the negative of +" |
| *Pleccative Math* (8 pp) | Lei_Sutton | Arms | Gentle intro; first, second and third order operations; ‖ ("???ion", idea by matthew); open questions about x^\|1 |

## How they fit with this repo

**Agreement.** All four agree with the book on everything they share. The multiplication table is the forced one
(`Arms.sign_table_forced`). Subtraction has one or two answers (`at_most_two`). Square roots are unique and cube
roots come in threes or not at all (`sqrt_unique`, `cube_roots`). There is no exponential homomorphism
(`no_exponential`).

**New to us, worth adopting or proving** (see `OPEN-PROBLEMS.md`):
- *Flat sum notation and convention* (Olivia, kurbusmax): `a + b + c` without brackets means the order-free sum
  `[a, b, c]` (our "fair total"); brackets mean nesting.
- *Bracket gap* (Olivia, Thm 3.4): any bracketing of three terms lands within the smallest magnitude of the flat
  sum, in the tripod's path distance. In fact the distance is *exactly* the smallest size; the book (ch. 4) proves it.
- *Damped wave* (Olivia, Thm 9.1). The flat exponential series E(|r) is exactly snap of the Plane exponential
  e^{r·|1}. It is 0 when e^{r·|1} points along an honest negative (60°, 180°, …), which gives her zeros
  rₘ = 2π(2m+1)/(3√3). Proved in the book (ch. 6) and checked numerically. This is a bridge theorem: an exponential native to the Arms
  that is consistent with `no_exponential`.
- *Mirabelle's theorem* (via Olivia, Thm 3.1): no continuous associative addition on the tripod. It is a
  topological route to the wall that `no_assoc_combination` reaches algebraically.
- *Mandelbrot*: Olivia's threshold a ≈ 1.100917 matches ours, ¼√(9+6√3), found independently.
- *Ray-pool method, flat polynomials (tie criterion), 3-ray Fourier matrix*: not covered in the book yet.

**Dimension** (Olivia §1.4 and Q17, Lei_Sutton's assumption 2). The tripod is intrinsically one-dimensional: a ray
label plus a size, a graph with one three-way fork. It needs two dimensions to draw. In the path distance every
pair of arms meets at 180°, forming a straight line on which ◎ is ordinary addition (`line_add`). So "each
axis is 180° from the other two, and 120° is only for drawing" is exactly right. The 120° comes from placing
the Arms in the Plane.

**Points to keep straight:**
- The triples doc orders coordinates (+, −, |). The book's recipes ⟨a,b,c⟩ use (+, |, blue). Same idea,
  different order.
- Some community docs read `|` as a sign only (Olivia), others as an operator too (`5|2 = 5 + |2`: kurbusmax,
  Lei_Sutton). The book follows the operator reading, with × always written out.

## Credits used elsewhere in the repo

Plane proposed independently on the server by Jimmy, James Pagán, Olivia Maxwell (⟨a,b,c⟩ pulls), forsnel and
angerberry. "Vector addition then project back" (= snap): CooCoo333. Multiplication table: Leppy and wilkal;
Kali's exhaustive search. Continuity objection to "it's just ℤ[ω]": wibbuffey.
