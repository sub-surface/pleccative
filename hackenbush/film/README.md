# Three-player Hackenbush and the third sign

`three_player_hackenbush.mp4`: a 1080p60 film, about 6 minutes, in light mode. It is made with manim, from `hackenbush3.py`.
`replay.mp4`: a minimal 57-second replay of a 24-edge game, made from `replay3.py` (`python -m manim -qh replay3.py Replay`). There is a 400 ms gap between cuts, and short pauses for the prediction, the tie on an arm, a round cancelling, and the greedy cut. The tree and moves are imported from `verify_h3.py`, so the film cannot drift away from the checked game.
`verify_h3.py`: a brute-force game solver that checks every claim the film makes. Run it with `python verify_h3.py`.

Render: `python -m manim -qh hackenbush3.py ThreePlayerHackenbush`. The output lands in `media/videos/...`.

## Conventions (open to change)

| choice | used here | alternative |
|---|---|---|
| who loses | the player who has no move on their turn (**one loser**) | the last player to move wins (one winner). For separate colours this gives the same information (the winner is the player who moves just before the loser), but in stacked positions the coalition incentives differ |
| turn order | Red → Green → Blue, i.e. the turn of ×\|: + → \| → \|² | the reverse order gives the mirror image: swap green and blue, i.e. take the complex conjugate |
| ground | one root vertex (the hub), so the tree *is* the tripod drawing | a ground line with three separate trees; nothing changes |
| picture | arm angles and palette from `archive/v4/code/figures.py` (+ at 30°, \| at −90°, \|² at 150°) | |
| value | **planar**: a pleccative integer ⟨a,b,c⟩ ∈ ℤ[ω] | axial/add360. This **loses information**: ⟨5,3,0⟩ and ⟨2,0,0⟩ are both +2 in add360, yet Blue loses the first and Green loses the second |

## Findings (all checked in `verify_h3.py`)

1. **Separate colours.** If no edge holds up an edge of another colour, the outcome depends only on the recipe ⟨a,b,c⟩ modulo ⟨1,1,1⟩. Two positions behave identically next to every other position exactly when their recipes agree. So these positions *are* ℤ[ω], and one round of play is +1 + |1 + |²1 = 0.
2. **The loser is the colour with the lowest directional score** (canon §7). Equivalently, it is the player whose arm the value points away from. Each player's losing zone is the 120° slice opposite their own arm, so Red's zone is centred on the honest −1.
3. **The tripod's arms are the ties.** On an arm, two players have equal score, and the one who moves first runs out first. The community drawing turns out to be the decision boundary.
4. **0 means "the player to move loses"**, as in Conway's theory. A tree that looks the same after a third of a turn (with colours moved round) has z = |z, so z = 0.
5. **Each move steps the value one unit away from the mover's arm**, and a full round traces a small triangle back to where it started. A careless cut lower down jumps several steps at once. In the film, Green's greedy cut would land on −|1, in the middle of Green's own losing zone.
6. The film's starting tree ⟨5,6,4⟩ reduces to ⟨1,2,0⟩ = +1 + |2 = √−3.
7. **Stacked colours break it.** The smallest example is a V of two red edges, one holding a green edge and the other a blue edge. Its recipe is ⟨2,1,1⟩ = +1, which with separate colours would mean Green loses. Here Red chooses who loses (a kingmaker), so the set of possible losers is {Green, Blue}, like a sum in a hyperfield.
