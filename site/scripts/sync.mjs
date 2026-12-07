// Copy the PDFs and figures from archive/v4/ (the frozen LaTeX era), and the Hackenbush films from hackenbush/film/, into public/ before
// each build. These copies are generated: they are git-ignored (see the root .gitignore), so edit the sources.
// A missing source keeps whatever copy is already in public/.
import { copyFileSync, existsSync, mkdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const site = join(here, '..');
const paper = join(site, '..', 'archive', 'v4');
const pub = join(site, 'public');
const film = join(site, '..', 'hackenbush', 'film');
mkdirSync(join(pub, 'figs', 'v4'), { recursive: true });

const pdfs = ['pleccative.pdf', 'primer.pdf', 'cheatsheet-arms.pdf', 'cheatsheet-plane.pdf',
  'primes-poster.pdf', 'mandelbrot.pdf', 'exponents.pdf'];
const figs = ['mandel-classic.png', 'mandel-mirror.png', 'mandel-quartic.png', 'mandel-snap.png',
  'zoom-quartic.mp4', 'zoom-poster.jpg', 'og.png',
  'v4/newton.png', 'v4/colour-z.png', 'v4/colour-z2.png', 'v4/colour-z3.png', 'v4/arms-race.png', 'v4/primes-big.jpg', 'v4/zoom-strip.png',
  'fig_weil.png', 'fig_race.png', 'fig_primes.png', 'fig_plate.png'];

const copy = (src, dst, label) => {
  if (existsSync(src)) { copyFileSync(src, dst); console.log(`sync: ${label}`); }
  else console.log(`sync: ${label} not found, keeping the existing copy`);
};
for (const f of pdfs) copy(join(paper, f), join(pub, f), `archive/v4/${f}`);
for (const f of figs) copy(join(paper, 'figs', f), join(pub, 'figs', f), `archive/v4/figs/${f}`);

const films = { 'three_player_hackenbush.mp4': 'hackenbush-film.mp4', 'replay.mp4': 'hackenbush-replay.mp4' };
for (const [src, dst] of Object.entries(films)) copy(join(film, src), join(pub, 'figs', dst), `hackenbush/film/${src}`);
