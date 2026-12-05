# Planar vs Axial, who wins?

*Draft of the first post for the subreddit. The table is generated from `data/debate.toml` (run
`python tools/gen.py`); edit the prose freely. Paste everything below the line into Reddit's Markdown editor.*

---

I've been in the discord for a few days now, and there's lots of fun and exciting discussion.

Of the various systems proposed, the debate that seems most interesting to me is about what | ought be. Is it a
third **ray**, a direction of its own next to + and −, so that every number still has exactly one sign? Or is it a
third **direction in a plane**, so that +1, |1 and |²1 point a third of a turn apart and the numbers fill in
everything between them?

Both start from the same drawing (three arms out of 0) and the same multiplication: sizes multiply, and signs
*turn*, a third of a turn for each |. So −1 × −1 = |1, and three |'s bring you back to +. Where they split is
**adding two numbers with different signs**.

**Axial (the Arms).** Numbers stay on the rays. Different signs pull against each other like a tug of war, and
the bigger one wins by the difference: +5 ◎ |7 = |2. It is exactly the number line, run on three rays instead of
two.

**Planar (the Plane).** Numbers add like arrows. +5 + |7 lands *between* the rays, at a new point. Nothing cancels
in pairs; only all three together do: +1 + |1 + |²1 = 0. These are the Eisenstein integers, which mathematicians
have studied since the 1840s.

## The main differences

<!-- gen:debate -->
<!-- generated from data/ by tools/gen.py; edit the data file -->
| | Axial (the Arms) | Planar (the Plane) |
|---|---|---|
| **What a number is** | 0, or one sign and one size: +5, \|7, −3 | any point of the triangular grid: a + b·\|1 + c·\|²1 |
| **Different signs meet** | tug of war: the bigger wins by the difference, +5 ◎ \|7 = \|2 | they don't cancel: +5 + \|7 is a new point between the rays |
| **What cancels** | any two equal sizes on different rays: +1 ◎ \|1 = 0 | all three together: +1 + \|1 + \|²1 = 0 |
| **Opposites** | two each: +1 cancels \|1 and −1 | exactly one: the opposite of +1 is half a turn away, off the rays |
| **Brackets** | matter when all three rays meet: (+1 ◎ \|1) ◎ −1 = −1 but +1 ◎ (\|1 ◎ −1) = +1 | never matter |
| **Undoing a sum** | a ◎ x = b has one or two answers | exactly one answer: subtract |
| **Multiplying** | sizes multiply, signs turn by thirds; spreads over ◎ | the same rule, extended to every point |
| **Roots** | one square root always; cube roots only for + | two square roots (or none); three cube roots |
| **Powers** | no exponential turns ◎ into × | the complex exponential |
| **Dimension** | one: three half-lines glued at 0 | two: a plane |
| **In algebra's words** | a commutative, non-associative 'magma' with 0; × is a group | a ring, the Eisenstein integers ℤ[ω] |
<!-- /gen:debate -->

## So who wins?

Neither, and that's the interesting part. **You can't have everything.** If every pair of rays behaves like the
ordinary number line, then +1 has to cancel *both* |1 and −1, and a number with two opposites forces brackets to
matter: (+1 ◎ |1) ◎ −1 = −1, but +1 ◎ (|1 ◎ −1) = +1. (This is proved in Lean, not just argued.) The Arms keep the
rays and give up brackets; the Plane keeps the brackets and gives up the rays.

And they're closer than they look. Take a point of the Plane and *snap* it onto a ray (take away the
middle total). Then **x ◎ y = snap(x + y)**: the Arms are the Plane, snapped after every single step. Snap only
once at the end and you get the server's "flat sum" `[x, y, z]`, which never depends on brackets.

So the real question is what you want a number to be:

- a **sign and a size**, like the drawing, and you'll live with two opposites and brackets that matter;
- or a **point you can compute with**, where everything works like ordinary arithmetic, and the rays are just three
  special directions.

Which do you prefer, and why? Is there a third option that keeps more of both? (People have tried: hyperfields,
six rays, colours mod p. Each gives up something else.)

---

Everything here is written up, with proofs (some checked by the Lean proof assistant) and a calculator for both
systems:

- the site: https://pleccative.subsurfaces.net (the side-by-side page is [/debate](https://pleccative.subsurfaces.net/debate))
- the book and code: https://github.com/sub-surface/pleccative
- the discord, where all of this came from

Credit to Snowval for the original drawing, and to everyone on the server who built both systems.
