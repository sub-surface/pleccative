# site/

[pleccative.subsurfaces.net](https://pleccative.subsurfaces.net): Astro 7 static pages plus one Cloudflare Worker
(config in the root `wrangler.toml`).

```sh
npm ci
npm run build          # runs scripts/sync.mjs first: copies PDFs/figures from paper/ and films from hackenbush/film/
npx wrangler dev       # from the repo root: site + Worker + Durable Objects locally
node --test test/      # engine tests (no dependencies)
```

Files that `scripts/sync.mjs` copies into `public/` are git-ignored, so edit their sources in `paper/` or
`hackenbush/film/` instead. Deploy with `npx wrangler deploy` from the repo root. Stop any `astro preview` first,
because it locks a native module and `npm ci` then fails with EPERM.

## Layout

| Path | What |
|---|---|
| `src/pages/` | One `.astro` per page: `index`, `play` (the playground), `arms` (Arms & Plane), `primes`, `race`, `mandelbrot`, `homes`, `gallery`, `library`, `hackenbush`, `404`. |
| `src/layouts/Base.astro` | Shared frame: header, dark mode, keyboard shortcuts, pager. |
| `src/components/` | `Term.astro` (a key word with a tooltip, from `data/terms.toml`), `Ex.astro` (a playground link). |
| `src/scripts/` | Browser modules. **Arithmetic:** `plec.js` (Plane), `arms.js` (Arms; also used by the API), `playmath.js` (the playground's expression language, both systems), `draw.js`. **Hackenbush:** `hb.js` (rules, positions, records), `hb-solve.js` (exact solver, bots), `hb-engine.js` (Web Worker), `hb-draw.js` (SVG), `hb-client.js` (page and rooms), `hb-setup.js`, `hb-demos.js`, `hb-rating.js`. Also `quotes.js`. |
| `worker/` | `index.js` (headers, the JSON API `/api/arms` and `/api/plane`, routing), `hb-room.js` (rooms and lobby Durable Objects), `hb-ratings.js`, `hb-admin.js`. |
| `test/` | `hb.test.mjs` (unit), `hb-e2e.mjs` and `hb-stress.mjs` (run against `wrangler dev`), `hb-admin.mjs`. |
| `scripts/` | `sync.mjs` (prebuild copy), `admin-hash.mjs`. |
| `public/` | Fonts, favicon, posters, `data/race.json` (from `code/export_site.py`), and the synced copies. |

The API is open: for example `GET /api/arms?op=combine&x=+5&y=|7` returns `|2`. The header of `worker/index.js`
lists every operation.
