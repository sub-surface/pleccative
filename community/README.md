# Community work

Write-ups by people on the server, what each one contributes, and how it connects to the rest of this repo.
The PDFs themselves are not stored here until their authors say they're happy for them to be; ask on the server.

To add yours, open a pull request or an issue with a row below, a short summary and a link to where the doc lives.

## Working documents

- [`identities.typ`](identities.typ): identities, inverses, anticombination, negation, injectivity and the maps
  that respect the operations, on the axes and in the Plane. From the voice chats; checks in
  `code/identities_check.py` (I1–I16).
- [`../paper/triaxial.typ`](../paper/triaxial.typ): *Triaxial arithmetic*, the community's write-up of the axial system in
  Otoor's notation (⊕ combination = ◎, ⊗ fusion = ×), grown from Otoor's draft with Elisia's tripod geometry (the Onze-Hong method),
  Bravodius's η and μ, k's assimilation and Leon's tables. Every Lean tag is checked against
  `lean/Triaxial.lean` (`python tools/triaxial_cert.py`). Its planar companion is
  [`../paper/planar.typ`](../paper/planar.typ).

## Index

| Doc | Author(s) | System | Highlights |
|---|---|---|---|
| *Pleccative Mathematics* (22 pp) | Olivia Maxwell | Axial | Flat sum `[x₁,…,xₙ]`; trilemma; bracket gap; ray-pool equation solving; flat polynomials; 3-ray Fourier matrix; damped wave E(\|r); Mandelbrot; dimension; 14 problems, 17 Q&As |
| *An attempt to formalize fundamental operations* (4 pp) | kurbusmax (proofreading and TikZ: clanker) | Axial | Clean reference for +, −, ×, ÷, powers and roots; `x\|y` as `x + \|y` |
| *Pleccatives as triples* (2 pp) | whiteboard, author not named | Plane | Triples ℕ³ with ⟨1,1,1⟩ ~ 0 form a group, and it is the Plane; "the arm called − is a direction, not the negative of +" |
| *An analysis of triaxial arithmetic* | Otoor | Axial | Combination, separation (one or two answers), fusion and diffusion with distributivity, exponentiation table; the basis of `triaxial.typ` |
| *A dive into pleccatives* | Elisia | Axial | Tripod distance; combination is twice the midpoint; brackets matter exactly when the middle outweighs the other two; combination and fusion are forced; only the identity and the mirror preserve both |
| *On Assimilation* | k (name: Vandell) | Axial | Brackets case by case; when `a` outweighs `b` and `c`, `a ⊕ (b ⊕ c) = (a ⊕ b) ⊖ c` (Lean: `k_case_one`); no single operation works in general (`no_assimilation`) |
| *Numbers with three signs* ([source](../paper/pleccative-algebra.typ), 27 pp) | Claude (Anthropic), submitted by mrcal17; built on the community's work | Axial | A restructured edition of `triaxial.typ` around the fold of the plane; flat equations are solvable exactly when the signs are divisible; more than (N − 1)n zeros on every N ≥ 3 rays; the category, K-theory and topology of the systems. Lean: `lean/Beyond.lean`. With an [audit](../AUDIT.md) of the papers and the Lean files |
| *Pleccative Math* (8 pp) | Lei_Sutton | Axial | Gentle intro; first, second and third order operations; ‖ ("???ion", idea by matthew); open questions about x^\|1 |

## How they fit with this repo

**Agreement.** All four agree with the book on everything they share. The multiplication table is the forced one
(`Axial.sign_table_forced`). Subtraction has one or two answers (`at_most_two`). Square roots are unique and cube
roots come in threes or not at all (`sqrt_unique`, `cube_roots`). There is no exponential homomorphism
(`no_exponential`).

**New to us, worth adopting or proving** (see `OPEN-PROBLEMS.md`):
- *Flat sum notation and convention* (Olivia, kurbusmax): `a + b + c` without brackets means the order-free sum
  `[a, b, c]` (the flat sum); brackets mean nesting.
- *Bracket gap* (Olivia, Thm 3.4): any bracketing of three terms lands within the smallest magnitude of the flat
  sum, in the tripod's path distance. In fact the distance is *exactly* the smallest size; the book (ch. 4) proves it.
- *Damped wave* (Olivia, Thm 9.1). The flat exponential series E(|r) is exactly snap of the Plane exponential
  e^{r·|1}. It is 0 when e^{r·|1} points along an honest negative (60°, 180°, …), which gives her zeros
  rₘ = 2π(2m+1)/(3√3). Proved in the book (ch. 6) and checked numerically. This is a bridge theorem: an exponential native to the axial system
  that is consistent with `no_exponential`.
- *Mirabelle's theorem* (via Olivia, Thm 3.1): no continuous associative addition on the tripod. It is a
  topological route to the wall that `no_assoc_combination` reaches algebraically.
- *Mandelbrot*: Olivia's threshold a ≈ 1.100917 matches ours, ¼√(9+6√3), found independently.
- *Ray-pool method, flat polynomials (tie criterion), 3-ray Fourier matrix*: not covered in the book yet.

**Dimension** (Olivia §1.4 and Q17, Lei_Sutton's assumption 2). The tripod is intrinsically one-dimensional: a ray
label plus a size, a graph with one three-way fork. It needs two dimensions to draw. In the path distance every
pair of arms meets at 180°, forming a straight line on which ◎ is ordinary addition (`line_add`). So "each
axis is 180° from the other two, and 120° is only for drawing" is exactly right. The 120° comes from placing
the axial system in the Plane.

**Points to keep straight:**
- The triples doc orders coordinates (+, −, |). The book's recipes ⟨a,b,c⟩ use (+, |, blue). Same idea,
  different order.
- Some community docs read `|` as a sign only (Olivia), others as an operator too (`5|2 = 5 + |2`: kurbusmax,
  Lei_Sutton). The book follows the operator reading, with × always written out.

## Credits

The one list of who contributed what is `data/credits.toml`; the book's acknowledgements and this list are
generated from it.

<!-- gen:credits -->
<!-- generated from data/ by tools/gen.py; edit the data file -->
- **Snowval (@kittenfacerb)**: the drawing
- **Granderutai**: running the server
- **Lepanem, wilkal and Kali**: the sign table and its alternatives
- **CooCoo333**: the snap picture ("vector addition then project back")
- **Jimmy, James Pagán, Olivia Maxwell, forsnel and angerberry**: proposing the Plane
- **wibbuffey**: the objection to it
- **mcbagz and 360Genius**: subtracting the smallest total (the flat sum)
- **Nicole**: the turns multiplication
- **Zappiks**: triplication and branching inverses
- **Olivia Maxwell**: the flat-sum notation, the bracket gap, the flat exponential and clear thinking about dimension
- **Mirabelle**: the continuity theorem
- **kurbusmax (with clanker)**: the reference write-up of the operations
- **Lei_Sutton**: the 180-degree picture
- **the author of the triples whiteboard**: "the arm called − is a direction, not the negative of +"
- **Claud**: the three-dimensional tug-of-war graph
- **Asurix, BenBoi, megvmi, matthew1342123, stathx, JanStastny and mrsus_**: questions that shaped chapters
- **@boundless_boi**: pleccative chemistry
- **Elisia**: the Onze-Hong method: tripod distance, combination as twice the midpoint, the middle-weight criterion, and the identity of fusion worked out step by step
- **maya**: presentations of the pleccative numbers as an algebra over the reals
<!-- /gen:credits -->

## Glossary

What people say on the server, and the words our documents use.

<!-- gen:glossary -->
<!-- generated from data/ by tools/gen.py; edit the data file -->
| said on the server | in our documents |
|---|---|
| the Arms, axial system, the tug of war, add360, ◎ | the triaxial numbers; combination ⊕ |
| size, length | magnitude (Otoor's word): a number is 0 or a sign and a magnitude |
| ray totals, `[x, y, z]`, "all at once", fair total | flat sum |
| pleccative, \| | the sign \| (= 2 in ℤ₃) |
| negative, − (the drawing's blue ray) | the sign − (= 1 in ℤ₃); never \|² on the axes |
| Ring Multiplication, Rotational multiplication, Triplication, × | fusion ⊗ (signs add, magnitudes multiply) |
| anticombination, ⊖, "x = 5, 3" multivalued answers | separation ⊖: a ⊖ b = {x : b ⊕ x = a}, one or two answers |
| dividing ÷ | diffusion ⊘ |
| colour vector, triples, ⟨a,b,c⟩ pulls, the Plane | planar numbers a + bω + cω² (planar.typ) |
| "vector addition then project back" | snap (planar.typ) |
| η, μ, fractional signs | the nine signs (sign ⅓ is η, ⅔ is μ); the tower 3, 9, 27, … is the Prüfer 3-group |
<!-- /gen:glossary -->
