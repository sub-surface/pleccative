// Before each build, put generated files into public/. They are git-ignored (see the root .gitignore): edit the sources.
//   triaxial.pdf          compiled from ../paper/triaxial.typ with Typst, if typst is installed; otherwise ../triaxial.pdf is copied
//   lean/Triaxial-map.png from ../paper/cert/
//   figs/…                the planar corner's pictures from archive/v4/figs/, and the Hackenbush films from hackenbush/film/
// A missing source keeps whatever copy is already in public/.
import { copyFileSync, existsSync, mkdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const here = dirname(fileURLToPath(import.meta.url));
const site = join(here, '..');
const root = join(site, '..');
const pub = join(site, 'public');
const archive = join(root, 'archive', 'v4');
const film = join(root, 'hackenbush', 'film');
for (const d of ['figs/v4', 'lean']) mkdirSync(join(pub, d), { recursive: true });

const copy = (src, dst, label) => {
  if (existsSync(src)) { copyFileSync(src, dst); console.log(`sync: ${label}`); }
  else console.log(`sync: ${label} not found, keeping the existing copy`);
};

// the paper
const typst = spawnSync('typst', ['compile', join(root, 'paper', 'triaxial.typ'), join(pub, 'triaxial.pdf')], { stdio: 'inherit', shell: process.platform === 'win32' });
if (typst.status === 0) console.log('sync: triaxial.pdf compiled with typst');
else copy(join(root, 'triaxial.pdf'), join(pub, 'triaxial.pdf'), 'triaxial.pdf (typst unavailable; copying the last build)');

// the Lean map
copy(join(root, 'paper', 'cert', 'Triaxial-map.png'), join(pub, 'lean', 'Triaxial-map.png'), 'paper/cert/Triaxial-map.png');

// the planar corner's pictures
const figs = ['mandel-classic.png', 'mandel-mirror.png', 'mandel-quartic.png', 'mandel-snap.png',
  'zoom-quartic.mp4', 'zoom-poster.jpg', 'og.png',
  'v4/newton.png', 'v4/colour-z.png', 'v4/colour-z2.png', 'v4/colour-z3.png', 'v4/arms-race.png', 'v4/primes-big.jpg', 'v4/zoom-strip.png',
  'fig_weil.png', 'fig_race.png', 'fig_primes.png', 'fig_plate.png'];
for (const f of figs) copy(join(archive, 'figs', f), join(pub, 'figs', f), `archive/v4/figs/${f}`);

const films = { 'three_player_hackenbush.mp4': 'hackenbush-film.mp4', 'replay.mp4': 'hackenbush-replay.mp4' };
for (const [src, dst] of Object.entries(films)) copy(join(film, src), join(pub, 'figs', dst), `hackenbush/film/${src}`);
