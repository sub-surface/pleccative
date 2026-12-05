// Three-player Hackenbush: the rules, the fair position generator, layout and position codes.
// One module, imported unchanged by the page and by the Worker's room Durable Object, so the server
// re-checks every cut with the same code the browser used to offer it.
//
// A position is a forest hanging from one ground point (the hub). Edge i has a parent edge par[i] < i, or -1
// for the ground; a colour col[i] in R, G, B; and an arm arm[i] in 0, 1, 2 that only says where to draw it.
// Players move in the order R -> G -> B (the turn of x|: + -> | -> |^2). On your turn you cut one edge of your
// colour; everything no longer joined to the ground falls. A player who has no edge on their turn is out.
// Play continues until one player is left: the first out is third, the second out is second.
// The last two play an ordinary two-player game, which is Conway's Hackenbush.

export const COLOURS = ['R', 'G', 'B'];
export const NAME = { R: 'Red', G: 'Green', B: 'Blue' };
export const SIGN = { R: '+', G: '|', B: '|²' };
export const ARM_DEG = [30, -90, 150];
export const MAX_EDGES = 96;
export const POINTS = [2, 1, 0];          // for first, second and third place

const nextColour = (c) => COLOURS[(COLOURS.indexOf(c) + 1) % 3];
const shift = (c, k) => COLOURS[(COLOURS.indexOf(c) + k) % 3];

// ------------------------------------------------------------------ positions
export function validate(pos) {
  if (!pos || !Array.isArray(pos.par) || typeof pos.col !== 'string' || !Array.isArray(pos.arm)) return false;
  const n = pos.par.length;
  if (n < 1 || n > MAX_EDGES || pos.col.length !== n || pos.arm.length !== n) return false;
  for (let i = 0; i < n; i++) {
    const p = pos.par[i];
    if (!Number.isInteger(p) || p < -1 || p >= i) return false;
    if (!COLOURS.includes(pos.col[i])) return false;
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
 */
export function generate(seed, perLimb = 6) {
  const n = Math.max(2, Math.min(12, perLimb | 0));
  const rand = rng(seed);
  for (let attempt = 0; attempt < 64; attempt++) {
    const par = [-1], col = [COLOURS[Math.floor(rand() * 3)]], depth = [1], kids = [0];
    for (let i = 1; i < n; i++) {
      // Prefer shallow parents with few children, so limbs branch rather than grow into long stalks.
      const w = par.map((_, j) => (depth[j] >= 5 || kids[j] >= 3 ? 0 : 1 / (1 + kids[j]) / depth[j]));
      const total = w.reduce((s, x) => s + x, 0);
      let r = rand() * total, p = 0;
      while (r > w[p]) { r -= w[p]; p++; }
      if (rand() < 0.12 && kids.filter((k, j) => par[j] === -1).length < 2) p = -1;   // a second root, sometimes
      par.push(p);
      depth.push(p < 0 ? 1 : depth[p] + 1);
      kids.push(0);
      if (p >= 0) kids[p]++;
      col.push(p >= 0 && rand() < 0.5 ? col[p] : COLOURS[Math.floor(rand() * 3)]);
    }
    const stacked = par.filter((p, i) => p >= 0 && col[p] !== col[i]).length;
    const colours = new Set(col);
    if (stacked < Math.max(2, Math.floor(n / 3)) || colours.size < 2) continue;
    return symmetric({ par, col: col.join('') });
  }
  return symmetric({ par: [-1, 0], col: 'RG' });
}

/** Copy a limb onto the three arms, shifting colours by one step per arm. */
export function symmetric(limb) {
  const n = limb.par.length;
  const pos = { par: [], col: '', arm: [] };
  for (let k = 0; k < 3; k++) {
    for (let i = 0; i < n; i++) {
      pos.par.push(limb.par[i] < 0 ? -1 : limb.par[i] + k * n);
      pos.col += shift(limb.col[i], k);
      pos.arm.push(k);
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
// A game is a position plus a list of actions: an edge index (a cut), or 'xR' / 'xG' / 'xB' (that colour
// resigned or lost on time). Everything else is derived by replaying, so the record is the whole truth.

export function start(pos) {
  const st = { pos, sub: subtrees(pos), alive: new Array(pos.par.length).fill(true), turn: 'R', out: [], over: false, ply: 0 };
  settle(st);
  return st;
}

export const hasMove = (st, c) => !st.out.includes(c) && st.alive.some((a, i) => a && st.pos.col[i] === c);
export const remaining = (st) => COLOURS.filter((c) => !st.out.includes(c));

/** Put out every player who is to move with nothing to cut, until someone can move or one player is left. */
function settle(st) {
  while (!st.over) {
    if (remaining(st).length <= 1) { st.over = true; return; }
    if (hasMove(st, st.turn)) return;
    st.out.push(st.turn);
    advance(st);
  }
}

function advance(st) {
  if (remaining(st).length <= 1) { st.over = true; return; }
  let c = nextColour(st.turn);
  while (st.out.includes(c)) c = nextColour(c);
  st.turn = c;
}

export function canCut(st, e, colour = st.turn) {
  return !st.over && Number.isInteger(e) && e >= 0 && e < st.alive.length && st.alive[e]
    && st.pos.col[e] === colour && colour === st.turn;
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

/** A player leaves (resigns, runs out of time, abandons). Their edges stay, frozen: nobody can cut them. */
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

export function replay(pos, actions, analysis = false) {
  const st = start(pos);
  for (const a of actions) if (apply(st, a, analysis) === null) throw new Error(`illegal action ${a} at ply ${st.ply}`);
  return st;
}

/** Actions are edge indices, 'p' (analysis pass) or 'x' + colour (forfeit). Anything else is junk. */
export const isAction = (a) => (Number.isInteger(a) && a >= 0 && a < MAX_EDGES) || a === 'p' || /^x[RGB]$/.test(a);

/** Finishing order, best first: [winner, second, third]. Only meaningful once st.over. */
export const ranking = (st) => [...remaining(st), ...[...st.out].reverse()];

export const counts = (st) => COLOURS.map((c) => st.alive.filter((a, i) => a && st.pos.col[i] === c).length);

/** No alive edge holds up an edge of another colour, so nobody can touch anyone else's edges. */
export const separated = (st) => st.alive.every((a, i) => !a || st.pos.par[i] < 0 || st.pos.col[st.pos.par[i]] === st.pos.col[i]);

/** Name of a reduced recipe <a,b,c> as a Plane number, e.g. "+1 + |2". */
export function planeName(rec) {
  const m = Math.min(...rec);
  const r = rec.map((x) => x - m);
  const terms = COLOURS.map((c, i) => (r[i] ? `${SIGN[c]}${r[i]}` : null)).filter(Boolean);
  return terms.length ? terms.join(' + ') : '0';
}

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
