// Exact analysis of three-player Hackenbush positions. Runs in a Web Worker on the page and in the tests.
//
// Three questions have exact answers:
//   nextOut   who can be the next player out, if everyone simply avoids being next out (a set: when it has two
//             members, somebody else's choice decides between them, a kingmaker)
//   safe      can a player avoid being next out even if all the others gang up on them (a two-team game, so it
//             always has a yes-or-no answer)
//   conway    with two players left it is Conway's Hackenbush, and the value is a number: positive means the
//             earlier colour wins whoever starts, negative the later colour, 0 the player to move loses
// Every search stops at the next elimination, and gives up (returns null) past a state budget.
import { COLOURS, subtrees, generate, start } from './hb.js';

const LIMIT = 400000;
class TooBig extends Error {}

/** Compact search state from a game state of hb.js. Alive edges are a BigInt bitmask. */
export function prepare(st) {
  const n = st.pos.par.length;
  const sub = subtrees(st.pos).map((xs) => xs.reduce((m, x) => m | (1n << BigInt(x)), 0n));
  const mask = {};
  for (const c of COLOURS) mask[c] = st.pos.col.split('').reduce((m, k, i) => (k === c ? m | (1n << BigInt(i)) : m), 0n);
  let alive = 0n;
  for (let i = 0; i < n; i++) if (st.alive[i]) alive |= 1n << BigInt(i);
  const live = COLOURS.filter((c) => !st.out.includes(c));
  return { sub, mask, alive, turn: st.turn, live };
}

const bits = (m) => { const out = []; let i = 0; while (m) { if (m & 1n) out.push(i); m >>= 1n; i++; } return out; };
const after = (live, c) => live[(live.indexOf(c) + 1) % live.length];

function moves(P, alive, c) {
  return bits(alive & P.mask[c]);
}

/** Set of players (array) who can be the next one out. */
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
// Every Blue-Red Hackenbush position is a number, so G = {L | R} is the simplest number strictly between the
// best Left option and the best Right option. Dyadic rationals are exact in doubles at these sizes.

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

/** Value with left = the earlier remaining colour (in R, G, B order). Only for two players left. */
export function conway(P, alive = P.alive) {
  if (P.live.length !== 2) return null;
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

/**
 * The fair generator: symmetric positions (hb.generate), and among those the "open" ones, where with Red to
 * move any of the three could be the first out and no one is safe from a coalition. Tries a few seeds derived
 * from the given one, so a seed still names one position. Large limbs skip the check (it would cost seconds).
 */
export function fairPosition(seed, perLimb) {
  let first = null;
  for (let k = 0; k < 10; k++) {
    const s = (seed + Math.imul(k, 0x9e3779b9)) >>> 0;
    const pos = generate(s, perLimb);
    if (!first) first = { pos, seed: s, open: null };
    if (perLimb > 7) return first;
    const P = prepare(start(pos));
    const o = nextOut(P);
    if (o && o.length === 3 && !P.live.some((c) => safe(P, c))) return { pos, seed: s, open: true };
  }
  return { ...first, open: false };
}

/** Everything the analysis panel shows for one position, plus a verdict for each of the mover's cuts. */
export function analyse(st) {
  if (st.over) return { over: true };
  const P = prepare(st);
  const out = { live: P.live, turn: P.turn };
  if (P.live.length === 2) {
    out.conway = conway(P);
  } else {
    out.nextOut = nextOut(P);
    out.safe = Object.fromEntries(P.live.map((c) => [c, safe(P, c)]));
  }
  const nt = after(P.live, P.turn);
  out.cuts = moves(P, P.alive, P.turn).map((e) => {
    const a = P.alive & ~P.sub[e];
    if (P.live.length === 2) {
      const v = conway(P, a);
      return { e, value: v ? v.value : null };
    }
    return { e, nextOut: nextOut(P, a, nt) };
  });
  return out;
}
