// Exact analysis of three-player Hackenbush. Runs in a Web Worker on the page, in the room Durable Object (for
// bots and fair positions) and in the tests.
//
// With three players "who wins" needs a model of what players want. Ours, stated once:
//   every player maximises the points they can be sure of (2/1/0 for first, second, third; 1/1/0 when only the
//   first out loses), and when several cuts are equally sure, any of them might be played.
// So a position's value is a SET of possible finishing orders. One order means the result is forced; several
// mean somebody is indifferent and gets to choose for the others, a kingmaker.
// Other exact questions:
//   nextOut   who can be the next player out, if everyone simply avoids being next out
//   safe      can a player avoid being next out even if both others gang up on them (a two-team game)
//   conway    with two players left and no grey edges it is Conway's Hackenbush, and the value is a number
// Every search gives up (returns null) past a state budget, so a huge tree costs time, never a hang.
import { COLOURS, subtrees, generate, start, apply, decode, encode, rulesOf } from './hb.js';

export const LIMIT = 400000;
class TooBig extends Error {}

const bits = (m) => { const out = []; let i = 0; while (m) { if (m & 1n) out.push(i); m >>= 1n; i++; } return out; };
const after = (live, c) => {
  // next live colour after c in R -> G -> B order (c itself may already be out)
  for (let k = 1; k <= 3; k++) { const x = COLOURS[(COLOURS.indexOf(c) + k) % 3]; if (live.includes(x)) return x; }
  return null;
};

/** Compact search state from a game state of hb.js. Alive edges are a BigInt bitmask. */
export function prepare(st) {
  const n = st.pos.par.length;
  const sub = subtrees(st.pos).map((xs) => xs.reduce((m, x) => m | (1n << BigInt(x)), 0n));
  const mask = {};
  for (const c of [...COLOURS, 'N']) mask[c] = [...st.pos.col].reduce((m, k, i) => (k === c ? m | (1n << BigInt(i)) : m), 0n);
  let alive = 0n;
  for (let i = 0; i < n; i++) if (st.alive[i]) alive |= 1n << BigInt(i);
  const live = COLOURS.filter((c) => !st.out.includes(c)).join('');
  return { sub, mask, alive, turn: st.turn, live: [...live], liveStr: live, until: st.until || 'last', grey: mask.N !== 0n };
}

const moves = (P, alive, c) => bits(alive & (P.mask[c] | P.mask.N));

// ------------------------------------------------------------------ the rank-aware solver
/**
 * One memo for one position, shared by every question asked about it (a whole game review reuses it).
 * outcomes(alive, turn, live) is the set of finishing orders of the live players, best first, as strings.
 */
export class Solver {
  constructor(P, { budget = LIMIT } = {}) {
    this.P = P;
    this.points = rulesOf(P.until).points;
    this.budget = budget;
    this.memo = new Map();
  }

  /** Points the player at `place` gets among `n` live players: places are counted from the top. */
  pts(order, c) { return this.points[order.indexOf(c)]; }

  outcomes(a, t, live) {
    const key = a.toString(36) + t + live;
    const hit = this.memo.get(key);
    if (hit) return hit;
    if (this.memo.size > this.budget) throw new TooBig();
    const P = this.P;
    const ms = moves(P, a, t);
    let res;
    if (!ms.length) {
      // t is out. Its place is last among the live ones.
      const rest = live.replace(t, '');
      if (rest.length === 1 || (P.until === 'first' && live.length === 3)) res = [rest + t];
      else res = this.outcomes(a, after(rest, t), rest).map((s) => s + t);
    } else {
      const nt = after(live, t);
      let best = -1, keep = [];
      for (const e of ms) {
        const o = this.outcomes(a & ~P.sub[e], nt, live);
        const sure = Math.min(...o.map((s) => this.pts(s, t)));
        if (sure > best) { best = sure; keep = [o]; } else if (sure === best) keep.push(o);
      }
      res = [...new Set(keep.flat())].sort();
    }
    this.memo.set(key, res);
    return res;
  }

  /** The mover's sure points after cutting e, and the possible orders. */
  afterCut(a, t, live, e) {
    const o = this.outcomes(a & ~this.P.sub[e], after(live, t), live);
    return { e, orders: o, sure: Math.min(...o.map((s) => this.pts(s, t))) };
  }

  safeTry(fn) { try { return fn(); } catch (e) { if (e instanceof TooBig) return null; throw e; } }
}

/** Set of players (array) who can be the next one out, if everyone avoids being next out. */
export function nextOut(P, alive = P.alive, turn = P.turn) {
  const memo = new Map();
  const go = (a, t) => {
    const key = a.toString(36) + t;
    const hit = memo.get(key);
    if (hit) return hit;
    if (memo.size > LIMIT) throw new TooBig();
    const ms = moves(P, a, t);
    let res;
    if (!ms.length) res = new Set([t]);
    else {
      const nt = after(P.live, t);
      const outs = ms.map((e) => go(a & ~P.sub[e], nt));
      const good = outs.filter((s) => !s.has(t));
      res = new Set();
      for (const s of good.length ? good : outs) for (const x of s) res.add(x);
    }
    memo.set(key, res);
    return res;
  };
  try { return [...go(alive, turn)]; } catch (e) { if (e instanceof TooBig) return null; throw e; }
}

/** Can player x avoid being next out against everyone else together? */
export function safe(P, x, alive = P.alive, turn = P.turn) {
  const memo = new Map();
  const go = (a, t) => {
    const key = a.toString(36) + t;
    const hit = memo.get(key);
    if (hit !== undefined) return hit;
    if (memo.size > LIMIT) throw new TooBig();
    const ms = moves(P, a, t);
    let res;
    if (!ms.length) res = t !== x;
    else {
      const nt = after(P.live, t);
      res = t === x ? ms.some((e) => go(a & ~P.sub[e], nt)) : ms.every((e) => go(a & ~P.sub[e], nt));
    }
    memo.set(key, res);
    return res;
  };
  try { return go(alive, turn); } catch (e) { if (e instanceof TooBig) return null; throw e; }
}

// ------------------------------------------------------------------ Conway values (two players left)
// Every two-colour Hackenbush position is a number, so G = {L | R} is the simplest number strictly between the
// best Left option and the best Right option. Dyadic rationals are exact in doubles at these sizes. Frozen edges
// (a player who left) are fine: an edge nobody may cut is the same as gluing its ends. Grey edges are not: with
// them the value can be a nimber or worse, so conway() declines.

/** Simplest number x with lo < x < hi (lo may be -Infinity, hi +Infinity). */
export function simplest(lo, hi) {
  if (lo < 0 && hi > 0) return 0;
  if (hi <= 0) return -simplest(-hi, -lo);
  // 0 <= lo < hi: the smallest integer above lo if it fits, else the dyadic with the smallest denominator
  const n = Math.floor(lo) + 1;
  if (n < hi) return n;
  for (let d = 2; d < 2 ** 40; d *= 2) {
    const k = Math.floor(lo * d) + 1;
    if (k / d < hi) return k / d;
  }
  return (lo + hi) / 2;
}

/** Value with left = the earlier remaining colour (in R, G, B order). Only for two players left, no grey. */
export function conway(P, alive = P.alive) {
  if (P.live.length !== 2 || (P.mask.N & alive)) return null;
  const [L, R] = P.live;
  const memo = new Map();
  const go = (a) => {
    const key = a.toString(36);
    const hit = memo.get(key);
    if (hit !== undefined) return hit;
    if (memo.size > LIMIT) throw new TooBig();
    const lo = Math.max(-Infinity, ...moves(P, a, L).map((e) => go(a & ~P.sub[e])));
    const hi = Math.min(Infinity, ...moves(P, a, R).map((e) => go(a & ~P.sub[e])));
    const v = simplest(lo, hi);
    memo.set(key, v);
    return v;
  };
  try { return { left: L, right: R, value: go(alive) }; } catch (e) { if (e instanceof TooBig) return null; throw e; }
}

/** Write a dyadic as a fraction: 0.75 -> "3/4", -2 -> "−2". */
export function fraction(v) {
  if (v === null || v === undefined) return '?';
  const sign = v < 0 ? '−' : '';
  let x = Math.abs(v), d = 1;
  while (!Number.isInteger(x * d) && d < 2 ** 40) d *= 2;
  const num = Math.round(x * d);
  return d === 1 ? `${sign}${num}` : `${sign}${num}/${d}`;
}

// ------------------------------------------------------------------ fair positions
/**
 * The fair generator: symmetric positions (hb.generate), and among those the "open" ones, where with Red to
 * move any of the three could be the first out and no one is safe from a coalition. Tries a few seeds derived
 * from the given one, so a seed still names one position. Large limbs skip the check (it would cost seconds).
 */
export function fairPosition(seed, perLimb, opts = {}) {
  let first = null;
  for (let k = 0; k < 10; k++) {
    const s = (seed + Math.imul(k, 0x9e3779b9)) >>> 0;
    const pos = generate(s, perLimb, opts);
    if (!first) first = { pos, seed: s, open: null };
    if (perLimb > 7) return first;
    const P = prepare(start(pos));
    const o = nextOut(P);
    if (o && o.length === 3 && !P.live.some((c) => safe(P, c))) return { pos, seed: s, open: true };
  }
  return { ...first, open: false };
}

// ------------------------------------------------------------------ what the panel shows
/**
 * Everything the analysis panel shows for one position, plus a verdict for each cut the mover has:
 *   orders   possible finishing orders of the live players (best first), from the rank-aware solver
 *   sure     points each live player is sure of
 *   cuts     [{e, orders, sure, verdict}] verdict: 'best' keeps the mover's sure points, 'worse' loses some,
 *            'only' when it is the single cut that keeps them
 */
export function analyse(st, { budget = LIMIT, solver = null } = {}) {
  if (st.over) return { over: true };
  const P = prepare(st);
  const S = solver || new Solver(P, { budget });
  const out = { live: P.live, turn: P.turn, until: P.until, grey: !!(P.mask.N & P.alive) };
  const orders = S.safeTry(() => S.outcomes(P.alive, P.turn, P.liveStr));
  out.orders = orders;
  if (orders) out.sure = Object.fromEntries(P.live.map((c) => [c, Math.min(...orders.map((s) => S.pts(s, c)))]));
  if (P.live.length === 2) out.conway = conway(P);
  else {
    out.nextOut = nextOut(P);
    out.safe = Object.fromEntries(P.live.map((c) => [c, safe(P, c)]));
  }
  const cuts = moves(P, P.alive, P.turn).map((e) => S.safeTry(() => S.afterCut(P.alive, P.turn, P.liveStr, e)) || { e, orders: null, sure: null });
  const best = Math.max(...cuts.map((c) => (c.sure === null ? -1 : c.sure)));
  const nBest = cuts.filter((c) => c.sure === best).length;
  for (const c of cuts) c.verdict = c.sure === null ? null : c.sure < best ? 'worse' : nBest === 1 && cuts.length > 1 ? 'only' : 'best';
  out.cuts = cuts;
  out.best = best;
  return out;
}

/**
 * Review a whole game: for every cut, the points the mover could be sure of before it and after it. A drop is a
 * mistake (one point) or a blunder (two). Forfeits and passes are skipped. One memo serves the whole game.
 */
export function review(code, actions, until = 'last', { budget = LIMIT } = {}) {
  const pos = decode(code);
  const st = start(pos, until);
  const S = new Solver(prepare(st), { budget });
  const marks = [];
  for (const a of actions) {
    let mark = null;
    if (typeof a === 'number' && !st.over) {
      const P = prepare(st);
      const before = S.safeTry(() => Math.min(...S.outcomes(P.alive, P.turn, P.liveStr).map((s) => S.pts(s, P.turn))));
      const cutsAll = moves(P, P.alive, P.turn);
      const chosen = S.safeTry(() => S.afterCut(P.alive, P.turn, P.liveStr, a));
      if (before !== null && chosen) {
        const drop = before - chosen.sure;
        const alternatives = cutsAll.length;
        const keepers = drop === 0 && alternatives > 1
          ? cutsAll.filter((e) => S.safeTry(() => S.afterCut(P.alive, P.turn, P.liveStr, e).sure) === before).length : null;
        mark = { mover: P.turn, before, after: chosen.sure, drop, only: keepers === 1 };
      }
    }
    marks.push(mark);
    if (apply(st, a, true) === null) break;
  }
  return marks;
}

// ------------------------------------------------------------------ bots
/**
 * A bot's cut. Levels:
 *   'easy'    avoids cuts that drop its own edges for nothing, otherwise random
 *   'strong'  the solver's sure-points choice (random among equals); falls back to the greedy rule if too big
 * The greedy rule: prefer cuts that take down many of the others' edges and few of your own.
 */
export function botMove(st, level = 'strong', rand = Math.random, { budget = 120000 } = {}) {
  const P = prepare(st);
  const ms = moves(P, P.alive, P.turn);
  if (!ms.length) return null;
  const pick = (xs) => xs[Math.floor(rand() * xs.length)];
  const greedy = () => {
    const score = (e) => bits(P.alive & P.sub[e]).reduce((s, i) => s + (st.pos.col[i] === P.turn ? -1 : st.pos.col[i] === 'N' ? 0.2 : 0.6), 0);
    const best = Math.max(...ms.map(score));
    return pick(ms.filter((e) => score(e) >= best - 1e-9));
  };
  if (level === 'easy') return rand() < 0.5 ? greedy() : pick(ms);
  const S = new Solver(P, { budget });
  const scored = S.safeTry(() => ms.map((e) => S.afterCut(P.alive, P.turn, P.liveStr, e)));
  if (!scored) return greedy();
  const best = Math.max(...scored.map((c) => c.sure));
  return pick(scored.filter((c) => c.sure === best).map((c) => c.e));
}

// ------------------------------------------------------------------ puzzles
/** A seed from a day, 'YYYY-MM-DD': the same puzzle for everyone, everywhere. */
export function daySeed(day) {
  let h = 2166136261;
  for (const ch of `hackenbush:${day}`) { h ^= ch.charCodeAt(0); h = Math.imul(h, 16777619); }
  return h >>> 0;
}

/**
 * A "find the only cut" puzzle: a position a few plies into a game between easy bots, with three players
 * still in, where exactly one of the mover's cuts keeps the points they can be sure of (and that is at least
 * one point). Prefers puzzles whose answer is not the greedy cut. Deterministic in the seed.
 * Returns { code, actions, until, turn, answer, best, cuts: { e: sure }, greedy, tries } or null.
 */
export function findPuzzle(seed, { budget = 400000, maxTries = 400 } = {}) {
  const rand = rngOf(seed);
  let fallback = null;
  for (let t = 0; t < maxTries; t++) {
    const size = 4 + Math.floor(rand() * 3);
    const [shape, mix] = [['bush', 'mixed'], ['bush', 'mixed'], ['bush', 'tangled'], ['stalks', 'mixed']][Math.floor(rand() * 4)];
    const gseed = Math.floor(rand() * 2 ** 32);
    const plies = 2 + Math.floor(rand() * 5);
    const pos = generate(gseed, size, { shape, mix });
    const code = encode(pos);
    const st = start(pos, 'last');
    const actions = [];
    for (let k = 0; k < plies && !st.over; k++) {
      const e = botMove(st, 'easy', rand);
      if (e === null) break;
      apply(st, e);
      actions.push(e);
    }
    if (st.over || st.out.length) continue;
    const a = analyse(st, { budget });
    if (!a.cuts || a.cuts.length < 4 || a.cuts.some((c) => c.sure === null)) continue;
    const only = a.cuts.filter((c) => c.verdict === 'only');
    if (only.length !== 1 || a.best < 1) continue;
    const greedy = greedyCuts(st);
    const p = { code, actions, until: 'last', turn: st.turn, answer: only[0].e, best: a.best,
      cuts: Object.fromEntries(a.cuts.map((c) => [c.e, c.sure])), greedy: greedy.includes(only[0].e), tries: t + 1 };
    if (!p.greedy) return p;
    fallback ||= p;
  }
  return fallback;
}

function rngOf(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** The cuts a greedy player would like best: most of the others' edges down, fewest of their own. */
function greedyCuts(st) {
  const P = prepare(st);
  const ms = moves(P, P.alive, P.turn);
  const score = (e) => bits(P.alive & P.sub[e]).reduce((s, i) => s + (st.pos.col[i] === P.turn ? -1 : st.pos.col[i] === 'N' ? 0.2 : 0.6), 0);
  const best = Math.max(...ms.map(score));
  return ms.filter((e) => score(e) >= best - 1e-9);
}
