# Pleccative surreals: first experiments (2026-12-05)

Question: two-player Hackenbush builds Conway's surreal numbers (finite trees give the dyadic rationals; infinite
trees give ω, 1/3, ε, …). Does three-player Hackenbush give "pleccative surreals"?

Method: the rank-aware solver (`site/src/scripts/hb-solve.js`) on sums of stalks. Two positions P, Q are
*equivalent* when P+T and Q+T have the same set of finishing orders for every context T in a family, every first
mover, and both rule sets (last standing, first out). Scripts in this folder; each runs in seconds.

## Findings

1. **The pleccative integers are exact values of races.** (`probe-zero.mjs`) Adding one edge of each colour,
   R+G+B, changes nothing in any race ⟨a,b,c⟩ (a,b,c ≤ 3; 0 of 384 cases differ). So separated positions really
   are the integers ⟨a,b,c⟩ modulo ⟨1,1,1⟩, as the site says.

2. **Stacked positions have no three-player value of that kind.** (`probe-classes.mjs`, `surreal-probe.mjs`)
   Grouping 95 small positions by their behaviour in races, every stacked gadget (GR, BR, GRR, GR+GR, …) sits in a
   class of its own: none matches an integer, and none matches another gadget. It stays that way under a
   coarser test (only the points each player can be sure of). Even R+G+B ≡ ∅ fails once the context has stacks
   (33 of 2544 cases), because a free move becomes tempo when someone can knock out someone else's edges.
   The reason is the kingmaker: the outcome of a sum is not a function of the outcomes of its parts.

3. **Conway's halves come back exactly when the third player is gone.** (`probe-half.mjs`) A green edge with a
   red edge on top is half a green (green holds it up). With blue absent, GR+GR+R ≡ G+R holds in every context
   (0 of 150); with blue playing it fails in about a third of contexts.

4. **What survives: three pairwise values, and their "curl".** (`probe-curl.mjs`) For each pair of colours, freeze
   the third (it cannot be cut, but still falls, the site's rule for a player who has left) and take Conway's
   value. This triple (v_RG, v_GB, v_BR) adds exactly under sums. For a race ⟨a,b,c⟩ it is (a−b, b−c, c−a), which
   adds to 0. Stacked gadgets have a non-zero sum, the *curl*:

   | position | RG | GB | BR | curl |
   |---|---|---|---|---|
   | R+G+B | 0 | 0 | 0 | 0 |
   | RR+G | 1 | 1 | −2 | 0 |
   | GR | −1/2 | 1 | −1 | −1/2 |
   | RG | 1/2 | 1 | −1 | 1/2 |
   | GRR | −1/4 | 1 | −2 | −5/4 |
   | GR+BR | 1/2 | 0 | −1/2 | **0** |
   | GBRGBR | −5/8 | 5/8 | 5/8 | 5/8 |

   Curl-free combinations are points of a "surreal plane": GR+BR, a red edge held up half by green and half by
   blue, sits exactly at ⟨½, 0, 0⟩. But in real three-player play, two copies of GR+BR do *not* act like one red
   edge (149 of 384 contexts differ), so the triple is an invariant, not the value.

## Where this points

- The honest object is the **surreal plane**: triples of surreals with ⟨t,t,t⟩ = 0, the analogue of the
  Eisenstein integers with surreals for integers. Pairwise-frozen values map positions into it additively;
  integers land on the curl-free lattice; curl measures how much colours are stacked.
- Infinite trees then give ⟨ω,0,0⟩ (an infinite red stalk), ⟨1/3,…⟩ and so on, pair by pair. The solver cannot
  check these by brute force, but induction on stalks can.
- Open questions: (a) is there a coarser three-player equivalence, perhaps "who can be forced out first", under
  which curl-free gadgets *do* match the surreal plane? (b) Does the curl have a game meaning, such as tempo or
  how much one player can decide between the other two? (c) Which triples are realised by finite trees: all
  dyadic triples, or only some?

## Grey edges (2026-12-05)

Grey edges, which anyone may cut, do not bring numbers back; they take the game further from them. In two-player
Hackenbush they make Hackenbush Hotchpotch: one grey edge alone is the game * (whoever moves takes it and wins),
which is neither positive, negative nor zero, so it is not a surreal number. Mixed positions give the rest of
Conway's group of games (↑, *2, …). Within three players, a grey edge is also a free tempo move for whoever needs
one. The site's engine says "not a number: grey edges" for this reason.

## Fairness of the generator (`fairness.mjs`, 150 positions per setting, 15 edges, Red first)

| shape | colours | first mover doomed | kingmaker | sure points 1st / 2nd / 3rd to move |
|---|---|---|---|---|
| bushes | calm | 17% | 35% | 0.57 / 1.42 / 0.25 |
| bushes | mixed | 11% | 39% | 0.55 / 1.29 / 0.21 |
| bushes | tangled | 7% | 27% | 0.69 / 1.49 / 0.13 |
| stalks | calm | 0% | 26% | 0.74 / 1.53 / 0.03 |
| stalks | mixed | 5% | 40% | 0.58 / 1.28 / 0.08 |
| stalks | tangled | 5% | 38% | 0.57 / 1.28 / 0.15 |

(These are the "open" positions the server deals; unfiltered positions are worse: 14–33% doomed.)

- The seat matters far more than the shape: **second to move is strongly favoured** in every setting, and third is
  worst. No single symmetric position can be fair to the seats, which is why a match plays three games and rotates
  colours, so each player sits in each seat once. A one-game match is only as fair as the random seat draw.
- Kingmaking roughly doubles when a limb starts with a run of two of one colour (13–30% → about 53% in bushes),
  which supports the hunch that long runs at the base make kingmaking easier. Since every limb is copied round the
  three arms, everyone gets the same runs, so it changes the character of the game rather than its fairness.
- Tangled colours cap every run at one edge: fewest doomed first movers among bushes.
