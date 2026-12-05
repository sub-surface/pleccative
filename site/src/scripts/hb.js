// Three-player Hackenbush: the rules, the fair position generator, layout, position codes and game records.
// One module, imported unchanged by the page, the engine worker and the room Durable Object, so the server
// re-checks every cut with the same code the browser used to offer it.
//
// A position is a forest hanging from one ground point (the hub). Edge i has a parent edge par[i] < i, or -1
// for the ground; a colour col[i]; and an arm arm[i] in 0, 1, 2 that only says where to draw it.
// Colours: R, G, B belong to the players; N (grey, neutral) may be cut by anyone, as green edges are in
// Conway's Hackenbush Hotchpotch.
// Players move in the order R -> G -> B (the turn of x|: + -> | -> |^2). On your turn you cut one edge you may
// cut; everything no longer joined to the ground falls. A player who has nothing to cut on their turn is out.
// Rules variants (st.rules.until):
//   'last'   play on until one player is left: the first out is third, the second out second (the default)
//   'first'  the game ends when the first player is out; the other two share the win (the films' convention)
// With two players left it is a two-player game; without grey edges it is Conway's Hackenbush, a number.
import { GLYPH, E } from './plec.js';

export const COLOURS = ['R', 'G', 'B'];
export const NAME = { R: 'Red', G: 'Green', B: 'Blue', N: 'Grey' };
export const SIGN = { R: GLYPH[0], G: GLYPH[1], B: GLYPH[2] };
export const ARM_DEG = E.map(([x, y]) => Math.round((Math.atan2(y, x) * 180) / Math.PI));   // 30, -90, 150
export const MAX_EDGES = 96;
export const RULES = {
  last: { until: 'last', points: [2, 1, 0], name: 'Last one standing' },
  first: { until: 'first', points: [1, 1, 0], name: 'First out loses' },
};
export const POINTS = RULES.last.points;
export const SHAPES = {
  bush: 'Bushes: short limbs that branch.',
  stalks: 'Stalks: long thin chains with few branches.',
};
/**
 * How often the colour changes as you climb a branch: the chance that an edge keeps its parent's colour.
 * Calm positions have long runs of one colour (more of a race); tangled ones change colour at every joint,
 * so every edge holds up someone else's.
 */
export const MIXES = { calm: 0.7, mixed: 0.4, tangled: 0 };
/** Old settings named a third shape, 'tangle': it is bushes with tangled colours. */
export const shapeOpts = ({ shape, mix, neutral } = {}) =>
  shape === 'tangle' ? { shape: 'bush', mix: 'tangled', neutral } : { shape: SHAPES[shape] ? shape : 'bush', mix: MIXES[mix] !== undefined ? mix : 'tangled', neutral };

const ORDER = 'RGB';
const nextColour = (c) => ORDER[(ORDER.indexOf(c) + 1) % 3];
/** Move a colour k steps round the tripod. Grey stays grey. */
export const shift = (c, k) => (c === 'N' ? 'N' : ORDER[(ORDER.indexOf(c) + k) % 3]);
export const rulesOf = (until) => RULES[until] || RULES.last;

// ------------------------------------------------------------------ positions
export function validate(pos) {
  if (!pos || !Array.isArray(pos.par) || typeof pos.col !== 'string' || !Array.isArray(pos.arm)) return false;
  const n = pos.par.length;
  if (n < 1 || n > MAX_EDGES || pos.col.length !== n || pos.arm.length !== n) return false;
  for (let i = 0; i < n; i++) {
    const p = pos.par[i];
    if (!Number.isInteger(p) || p < -1 || p >= i) return false;
    if (!'RGBN'.includes(pos.col[i])) return false;
    if (![0, 1, 2].includes(pos.arm[i])) return false;
    if (p >= 0 && pos.arm[i] !== pos.arm[p]) return false;
  }
  return true;
}

/** Position code: "n.parents.colours.arms", e.g. "3.-1,0,0.RGB.000". URL-safe and readable. */
export const encode = (pos) => `${pos.par.length}.${pos.par.join(',')}.${pos.col}.${pos.arm.join('')}`;

export function decode(code) {
  const parts = String(code || '').trim().split('.');
  if (parts.length !== 4) return null;
  const n = Number(parts[0]);
  if (!Number.isInteger(n) || n < 1 || n > MAX_EDGES) return null;
  if (!/^-?\d+(,-?\d+)*$/.test(parts[1]) || !/^[0-2]+$/.test(parts[3])) return null;
  const pos = { par: parts[1].split(',').map(Number), col: parts[2].toUpperCase(), arm: parts[3].split('').map(Number) };
  return pos.par.length === n && validate(pos) ? pos : null;
}

/** Subtree of every edge (itself included), as index lists. */
export function subtrees(pos) {
  const n = pos.par.length;
  const sub = Array.from({ length: n }, (_, i) => [i]);
  for (let i = n - 1; i >= 0; i--) {
    const p = pos.par[i];
    if (p >= 0) for (const x of sub[i]) sub[p].push(x);
  }
  return sub;
}

/** Three stalks: a red edges on the red arm, b green, c blue. Its value is exactly the recipe <a,b,c>. */
export function stalks([a, b, c]) {
  const pos = { par: [], col: '', arm: [] };
  [a, b, c].forEach((len, k) => {
    for (let i = 0; i < len; i++) { pos.par.push(i ? pos.par.length - 1 : -1); pos.col += ORDER[k]; pos.arm.push(k); }
  });
  return pos.par.length ? pos : null;
}

/** Remove edge e and everything above it (the editor's delete). Returns a new, renumbered position. */
export function prune(pos, e) {
  const gone = new Set(subtrees(pos)[e]);
  const keep = pos.par.map((_, i) => i).filter((i) => !gone.has(i));
  const at = new Map(keep.map((i, k) => [i, k]));
  return { par: keep.map((i) => (pos.par[i] < 0 ? -1 : at.get(pos.par[i]))), col: keep.map((i) => pos.col[i]).join(''), arm: keep.map((i) => pos.arm[i]) };
}

/** Add an edge of colour c on top of edge p (or on the ground of arm `arm` when p is -1). */
export function grow(pos, p, c, arm = 0) {
  if (pos.par.length >= MAX_EDGES) return pos;
  return { par: [...pos.par, p], col: pos.col + c, arm: [...pos.arm, p < 0 ? arm : pos.arm[p]] };
}

/** Turn one arm into all three: arm k is copied with colours moved k steps round. */
export function symmetrise(pos, from = 0) {
  const idx = pos.par.map((_, i) => i).filter((i) => pos.arm[i] === from);
  if (!idx.length) return pos;
  const at = new Map(idx.map((i, k) => [i, k]));
  return symmetric({ par: idx.map((i) => (pos.par[i] < 0 ? -1 : at.get(pos.par[i]))), col: idx.map((i) => pos.col[i]).join('') }, from);
}

// ------------------------------------------------------------------ the fair generator
// mulberry32: small, fast, and identical in every JS engine, so a seed names one position forever.
export function rng(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * A position that looks the same after a third of a turn: one random limb, copied onto the three arms with
 * its colours moved one step round each time. Turning the picture by | and cycling the colours gives the same
 * picture, so no colour is favoured by the position itself; only the turn order differs, and a match rotates
 * that. The limb always stacks colours (an edge holding up another colour), or the game has no decisions.
 *   shape    'bush' | 'stalks' (see SHAPES; the old 'tangle' means bushes with mix 'tangled')
 *   mix      'calm' | 'mixed' | 'tangled' (see MIXES)
 *   neutral  how many grey edges each limb gets (0 to 3)
 */
export function generate(seed, perLimb = 6, opts = {}) {
  const { shape, mix, neutral = 0 } = shapeOpts(opts);
  const n = Math.max(2, Math.min(12, perLimb | 0));
  const grey = Math.max(0, Math.min(3, neutral | 0, n - 1));
  const rand = rng(seed);
  const pick = () => ORDER[Math.floor(rand() * 3)];
  const keepColour = MIXES[mix];
  for (let attempt = 0; attempt < 64; attempt++) {
    const par = [-1], col = [pick()], depth = [1], kids = [0];
    for (let i = 1; i < n; i++) {
      // Bushes prefer shallow parents with few children; stalks prefer the newest tip, so they grow long.
      const w = par.map((_, j) => {
        if (depth[j] >= (shape === 'stalks' ? 9 : 5) || kids[j] >= 3) return 0;
        if (shape === 'stalks') return kids[j] ? 0.15 : 1 + 2 * (j === i - 1);
        return 1 / (1 + kids[j]) / depth[j];
      });
      const total = w.reduce((s, x) => s + x, 0);
      let r = rand() * total, p = 0;
      while (r > w[p]) { r -= w[p]; p++; }
      if (shape !== 'stalks' && rand() < 0.12 && par.filter((q) => q === -1).length < 2) p = -1;   // a second root, sometimes
      par.push(p);
      depth.push(p < 0 ? 1 : depth[p] + 1);
      kids.push(0);
      if (p >= 0) kids[p]++;
      // keep the parent's colour with probability keepColour, otherwise change to one of the other two
      const c = p < 0 ? pick() : rand() < keepColour ? col[p] : shift(col[p], 1 + Math.floor(rand() * 2));
      col.push(c);
    }
    // grey edges replace some non-root edges, preferring ones that hold something up
    const slots = par.map((p, i) => i).filter((i) => i > 0).sort((x, y) => kids[y] - kids[x] || rand() - 0.5);
    for (const i of slots.slice(0, grey)) col[i] = 'N';
    const stacked = par.filter((p, i) => p >= 0 && col[p] !== col[i]).length;
    const colours = new Set(col.filter((c) => c !== 'N'));
    if (stacked < Math.max(2, Math.floor(n / 3)) || colours.size < 2) continue;
    return symmetric({ par, col: col.join('') });
  }
  return symmetric({ par: [-1, 0], col: 'RG' });
}

/** Copy a limb onto the three arms, shifting colours by one step per arm; the limb itself sits on arm `base`. */
export function symmetric(limb, base = 0) {
  const n = limb.par.length;
  const pos = { par: [], col: '', arm: [] };
  for (let k = 0; k < 3; k++) {
    for (let i = 0; i < n; i++) {
      pos.par.push(limb.par[i] < 0 ? -1 : limb.par[i] + k * n);
      pos.col += shift(limb.col[i], k);
      pos.arm.push((base + k) % 3);
    }
  }
  return pos;
}

/** True when turning by | (arm k -> k+1, colours one step round) maps the position to itself. */
export function isSymmetric(pos) {
  // Canonical string of each arm: a rooted coloured tree, children sorted, so drawing order doesn't matter.
  const key = (p) => {
    const canon = (i) => p.col[i] + '(' + p.par.map((q, j) => (q === i ? canon(j) : null)).filter(Boolean).sort().join() + ')';
    return [0, 1, 2].map((a) => p.par.map((q, i) => (q < 0 && p.arm[i] === a ? canon(i) : null)).filter(Boolean).sort().join());
  };
  const turned = { par: pos.par, col: [...pos.col].map((c) => shift(c, 1)).join(''), arm: pos.arm.map((a) => (a + 1) % 3) };
  const a = key(pos), b = key(turned);
  return a.every((s, i) => s === b[i]);
}

// ------------------------------------------------------------------ play
// A game is a position plus a list of actions: an edge index (a cut), 'p' (an analysis pass), or 'xR' / 'xG' /
// 'xB' (that colour resigned, lost on time or left). Everything else is derived by replaying, so the record is
// the whole truth.

export function start(pos, until = 'last') {
  const st = { pos, sub: subtrees(pos), alive: new Array(pos.par.length).fill(true), turn: 'R', out: [], over: false, ply: 0, until: rulesOf(until).until };
  settle(st);
  return st;
}

/** May colour c cut edge e (ignoring whose turn it is)? Grey edges are anyone's. */
export const mayCut = (st, e, c) => st.alive[e] && (st.pos.col[e] === c || st.pos.col[e] === 'N');
export const hasMove = (st, c) => !st.out.includes(c) && st.alive.some((a, i) => a && (st.pos.col[i] === c || st.pos.col[i] === 'N'));
export const remaining = (st) => COLOURS.filter((c) => !st.out.includes(c));

function finished(st) {
  return remaining(st).length <= 1 || (st.until === 'first' && st.out.length >= 1);
}

/** Put out every player who is to move with nothing to cut, until someone can move or the game is decided. */
function settle(st) {
  while (!st.over) {
    if (finished(st)) { st.over = true; return; }
    if (hasMove(st, st.turn)) return;
    st.out.push(st.turn);
    advance(st);
  }
}

function advance(st) {
  if (finished(st)) { st.over = true; return; }
  let c = nextColour(st.turn);
  while (st.out.includes(c)) c = nextColour(c);
  st.turn = c;
}

export function canCut(st, e, colour = st.turn) {
  return !st.over && Number.isInteger(e) && e >= 0 && e < st.alive.length && colour === st.turn && mayCut(st, e, colour);
}

/** Cut edge e for the player to move. Returns the edges that fell (e included), or null if illegal. */
export function cut(st, e) {
  if (!canCut(st, e)) return null;
  const fell = st.sub[e].filter((x) => st.alive[x]);
  for (const x of fell) st.alive[x] = false;
  st.ply++;
  advance(st);
  settle(st);
  return fell;
}

/**
 * A player leaves (resigns, runs out of time, abandons). Their edges stay, frozen: nobody can cut them, but they
 * still fall if something below them is cut. A frozen edge that never breaks is the same as gluing its two ends
 * together, so the last two still play ordinary two-colour Hackenbush on the shrunken tree.
 */
export function forfeit(st, c) {
  if (st.over || st.out.includes(c)) return false;
  st.out.push(c);
  st.ply++;
  if (st.turn === c) advance(st);
  settle(st);
  return true;
}

/** Analysis only: hand the move to the next player without cutting ('p' in a record). Never legal in a game. */
export function pass(st) {
  if (st.over) return false;
  st.ply++;
  advance(st);
  settle(st);
  return true;
}

export function apply(st, action, analysis = false) {
  if (typeof action === 'string' && /^x[RGB]$/.test(action)) return forfeit(st, action[1]) ? [] : null;
  if (action === 'p') return analysis && pass(st) ? [] : null;
  return cut(st, action);
}

export function replay(pos, actions, analysis = false, until = 'last') {
  const st = start(pos, until);
  for (const a of actions) if (apply(st, a, analysis) === null) throw new Error(`illegal action ${a} at ply ${st.ply}`);
  return st;
}

/** Actions are edge indices, 'p' (analysis pass) or 'x' + colour (forfeit). Anything else is junk. */
export const isAction = (a) => (Number.isInteger(a) && a >= 0 && a < MAX_EDGES) || a === 'p' || /^x[RGB]$/.test(a);

/** Finishing order, best first: [winner, second, third]. Only meaningful once st.over. */
export const ranking = (st) => [...remaining(st), ...[...st.out].reverse()];

/** Points by colour for a finished game under its rules. */
export function points(st) {
  const pts = rulesOf(st.until).points;
  return Object.fromEntries(ranking(st).map((c, place) => [c, pts[place]]));
}

/** Alive edges of each player's colour, [R, G, B]. Grey edges are counted separately (greyCount). */
export const counts = (st) => COLOURS.map((c) => st.alive.filter((a, i) => a && st.pos.col[i] === c).length);
export const greyCount = (st) => st.alive.filter((a, i) => a && st.pos.col[i] === 'N').length;

/** No alive edge holds up an edge of another colour and there is no grey edge: nobody can touch anyone else's. */
export const separated = (st) => st.alive.every((a, i) => !a || (st.pos.col[i] !== 'N' && (st.pos.par[i] < 0 || st.pos.col[st.pos.par[i]] === st.pos.col[i])));

/**
 * Separated positions with three players: who goes out first, by counting. Player c runs out at their
 * (count+1)-th turn; the earliest such moment loses. Equivalently: the colour whose arm the recipe points
 * furthest away from, ties going to whoever moves first.
 */
export function raceLoser(st) {
  const live = remaining(st);
  const order = [];
  let c = st.turn;
  for (let k = 0; k < 3; k++) { if (live.includes(c)) order.push(c); c = nextColour(c); }
  const n = counts(st);
  const when = (x) => n[COLOURS.indexOf(x)] * order.length + order.indexOf(x);
  return order.reduce((best, x) => (when(x) < when(best) ? x : best), order[0]);
}

// ------------------------------------------------------------------ names and records
/** Edge names: the k-th edge of a colour in drawing order is r1, g3, b2 or n1. */
export function edgeNames(pos) {
  const seen = { R: 0, G: 0, B: 0, N: 0 };
  return [...pos.col].map((c) => `${c.toLowerCase()}${++seen[c]}`);
}

export const RECORD_FORMAT = 'pleccative-hackenbush';

/**
 * A game record, written as JSON. Edge indices are the truth; `notation` repeats the moves as edge names for
 * people. Everything but position and moves is optional on import.
 */
export function toRecord({ code, actions, until = 'last', players = null, result = null, room = null, forfeits = null, date = null, cursor = null, note = null }) {
  const pos = decode(code);
  const names = pos ? edgeNames(pos) : [];
  const rec = {
    format: RECORD_FORMAT, version: 1,
    rules: { until: rulesOf(until).until, order: 'RGB', frozen: true },
    position: code,
    moves: actions,
    notation: actions.map((a) => (typeof a === 'number' ? names[a] : a === 'p' ? 'pass' : `${NAME[a[1]].toLowerCase()} leaves`)),
  };
  if (players) rec.players = players;
  if (result) rec.result = result;
  if (forfeits) rec.forfeits = forfeits;
  if (room) rec.room = room;
  if (cursor !== null && cursor !== actions.length) rec.cursor = cursor;
  if (note) rec.note = note;
  rec.date = date || new Date().toISOString();
  return rec;
}

/** Read a record (object or JSON text). Throws with a readable message if it does not replay. */
export function fromRecord(input) {
  let r = input;
  if (typeof r === 'string') { try { r = JSON.parse(r); } catch { throw new Error('That file is not JSON.'); } }
  if (!r || typeof r !== 'object') throw new Error('That is not a game record.');
  const code = r.position ?? r.code;
  const pos = decode(code);
  if (!pos) throw new Error('The record has no valid position code.');
  const moves = Array.isArray(r.moves) ? r.moves.slice(0, 800) : [];
  if (!moves.every(isAction)) throw new Error('The record has a move that is not a move.');
  const until = rulesOf(r.rules?.until).until;
  try { replay(pos, moves, true, until); } catch (e) { throw new Error(`The moves do not replay: ${e.message}.`); }
  const cursor = Number.isInteger(r.cursor) ? Math.max(0, Math.min(moves.length, r.cursor)) : moves.length;
  return { code: encode(pos), actions: moves, until, cursor, players: r.players || null, note: typeof r.note === 'string' ? r.note.slice(0, 500) : null };
}

// ------------------------------------------------------------------ drawing
/** Tip of every edge in unit coordinates (y up), the hub at the origin. Leaves share out the sideways room. */
export function layout(pos, step = 1, slot = 0.62) {
  const n = pos.par.length;
  const kids = Array.from({ length: n }, () => []);
  pos.par.forEach((p, i) => { if (p >= 0) kids[p].push(i); });
  const depth = new Array(n), side = new Array(n);
  for (let a = 0; a < 3; a++) {
    const roots = pos.par.map((p, i) => (p < 0 && pos.arm[i] === a ? i : -1)).filter((i) => i >= 0);
    const leaves = [];
    const walk = (i, d) => { depth[i] = d; if (!kids[i].length) leaves.push(i); kids[i].forEach((j) => walk(j, d + 1)); };
    roots.forEach((r) => walk(r, 1));
    leaves.forEach((i, k) => { side[i] = (k - (leaves.length - 1) / 2) * slot; });
    const fill = (i) => (side[i] ?? (side[i] = kids[i].reduce((s, j) => s + fill(j), 0) / kids[i].length));
    roots.forEach(fill);
  }
  // A wide arm fans out: keep each tip within 40 degrees of its arm, so neighbouring arms (120 apart) never touch.
  return pos.par.map((_, i) => {
    const t = (ARM_DEG[pos.arm[i]] * Math.PI) / 180;
    const r = depth[i] * step;
    const s = Math.max(-0.84 * r, Math.min(0.84 * r, side[i]));
    return [r * Math.cos(t) - s * Math.sin(t), r * Math.sin(t) + s * Math.cos(t)];
  });
}
