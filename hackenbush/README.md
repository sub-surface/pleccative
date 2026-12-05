# hackenbush/

Three-player Hackenbush: a game where each player cuts edges of their own colour. When no colour holds up another,
the positions are exactly the pleccative integers ⟨a,b,c⟩. You can play it at [/hackenbush](https://pleccative.subsurfaces.net/hackenbush). The game
engine itself lives in the site (`site/src/scripts/hb*.js`, rooms in `site/worker/hb-room.js`).

| Folder | What |
|---|---|
| `film/` | The six-minute manim film, the 57-second replay, and `verify_h3.py`, which checks every claim the film makes. Conventions and findings are in `film/README.md`. |
| `research/` | Experiments with the site's exact solver. `SURREALS.md` asks whether three-player Hackenbush gives "pleccative surreals", and `fairness.mjs` is a study of fair starting positions. Run any of them with `node hackenbush/research/<file>.mjs`. |
