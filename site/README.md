# site/

[pleccative.subsurfaces.net](https://pleccative.subsurfaces.net): Astro 7 static pages plus one Cloudflare Worker
(config in the root `wrangler.toml`).

```sh
npm ci
npm run build          # runs scripts/sync.mjs first: compiles ../paper/triaxial.typ (if typst is installed), copies figures and films
npx wrangler dev       # from the repo root: site + Worker + Durable Objects locally
node --test test/      # engine tests (no dependencies)
```

Files that `scripts/sync.mjs` writes into `public/` are git-ignored, so edit their sources (`paper/triaxial.typ`, `paper/cert/`, `archive/v4/figs/`,
`hackenbush/film/`) instead. Deploy with `npx wrangler deploy` from the repo root, on a machine with `typst` so the paper is rebuilt.
Stop any `astro preview` first, because it locks a native module and `npm ci` then fails with EPERM.

## Layout

| Path | What |
|---|---|
| `src/pages/` | `index` (home, with the tug-of-war toy), `play` (the playground), `tables` (tabular madness), `hackenbush`, `paper` (the PDF, the Lean certificate, key words), `404`; and `planar/`, the planar corner (`index`, `debate`, `primes`, `race`, `mandelbrot`, `homes`, `gallery`), older work on the plane, unmaintained. |
| `src/layouts/Base.astro` | Shared frame: masthead, dark mode, keyboard shortcuts, the quick calculator (press `=`), badges, the hazard tape on the planar corner. |
| `src/components/` | `Term.astro` (a key word with a tooltip, from `data/terms.toml`), `Ex.astro` (a playground link). |
| `src/scripts/` | **Arithmetic:** `triaxial.js`: the numbers, the four operations, flat sums, bracketings, powers, roots, the flat exponential, and the playground's expression language; used by every page, the API and the tests. `plec.js` and `draw.js`: the plane, for the planar corner. **Hackenbush:** `hb.js` (rules, positions, records), `hb-solve.js` (exact solver, bots), `hb-engine.js` (Web Worker), `hb-draw.js` (SVG), `hb-client.js` (page and rooms), `hb-setup.js`, `hb-demos.js`, `hb-rating.js`. Also `quotes.js`. |
| `worker/` | `index.js` (headers, the JSON API `/api/axial` and `/api/plane`, routing), `hb-room.js` (rooms and lobby Durable Objects), `hb-ratings.js`, `hb-admin.js`. |
| `test/` | `triaxial.test.mjs` (the engine against the definitions and the paper's theorems), `engines.test.mjs` (against the Python reference), `hb.test.mjs` (unit), `hb-e2e.mjs` and `hb-stress.mjs` (run against `wrangler dev`), `hb-admin.mjs`. |
| `scripts/` | `sync.mjs` (prebuild), `admin-hash.mjs`. |
| `public/` | Fonts, favicon, posters, `data/race.json` (from `code/export_site.py`), and the synced copies. |

The API is open: for example `GET /api/axial?op=combine&x=+5&y=|7` returns `|2`, and `GET /api/axial` lists every operation.
