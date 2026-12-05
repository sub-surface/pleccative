// Pleccative arithmetic: recipes <a,b,c> = a + b·ω + c·ω², with <1,1,1> = 0.
// Arms: + (red), | (green, ω), |² (blue, ω²). Multiplying by |1 is a third of a turn.

import { SCREEN } from '../data/palette.js'; // data/palette.toml
export const COL = {
  r: SCREEN.red, g: SCREEN.green, b: SCREEN.blue,
  gold: SCREEN.gold, ink: SCREEN.ink, faint: '#d9d1c1', paper: '#FBF7EE',
};
export const ARM = [COL.r, COL.g, COL.b];
export const GLYPH = ['+', '|', '|²'];

// ---------- integer recipes ----------
export const reduce = (v) => { const m = Math.min(...v); return v.map((x) => x - m); };
export const add = (x, y) => reduce([x[0] + y[0], x[1] + y[1], x[2] + y[2]]);
export const neg = ([a, b, c]) => reduce([b + c, a + c, a + b]);
export const sub = (x, y) => add(x, neg(y));
export const mul = ([a, b, c], [d, e, f]) =>
  reduce([a * d + b * f + c * e, a * e + b * d + c * f, a * f + b * e + c * d]);
export const conj = ([a, b, c]) => [a, c, b];
export const norm = ([a, b, c]) => a * a + b * b + c * c - a * b - b * c - c * a;
export const isZero = (v) => { const r = reduce(v); return r[0] === 0 && r[1] === 0 && r[2] === 0; };
export const eq = (x, y) => isZero(sub(x, y));
export const pow = (x, n) => { let r = [1, 0, 0]; for (let i = 0; i < n; i++) r = mul(r, x); return r; };

// a + bω form  <->  recipe
export const fromAB = (a, b) => reduce([a, b, 0]);
export const toAB = ([a, b, c]) => [a - c, b - c]; // since ω² = -1 - ω

// ---------- geometry ----------
// Arm directions in screen-free math coordinates (y up): + at 30°, | at -90°, |² at 150°.
// Multiplying by |1 turns clockwise in this drawing, as in the paper's figures.
const D = Math.PI / 180;
export const E = [[Math.cos(30 * D), Math.sin(30 * D)], [0, -1], [Math.cos(150 * D), Math.sin(150 * D)]];
export const xy = ([a, b, c]) => [a * E[0][0] + b * E[1][0] + c * E[2][0], a * E[0][1] + b * E[1][1] + c * E[2][1]];
// turn of a number, as a fraction of a full circle measured from the red arm, clockwise
export const turn = (v) => {
  const [x, y] = xy(v);
  if (x === 0 && y === 0) return null;
  let t = (30 * D - Math.atan2(y, x)) / (2 * Math.PI);
  t = ((t % 1) + 1) % 1;
  return Math.abs(t - 1) < 1e-9 ? 0 : t;
};
export const fromXY = (x, y) => {
  // real (non-integer) recipe with c = 0: solve x,y = a E0 + b E1
  const det = E[0][0] * E[1][1] - E[1][0] * E[0][1];
  const a = (x * E[1][1] - y * E[1][0]) / det;
  const b = (E[0][0] * y - E[0][1] * x) / det;
  return [a, b, 0];
};
export const dominant = (v) => {
  const r = reduce(v); const m = Math.max(...r);
  const idx = [0, 1, 2].filter((i) => r[i] === m);
  return idx;
};

// ---------- rational recipes {v:[a,b,c], d} meaning v/d ----------
const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
export const ratNorm = ({ v, d }) => {
  let r = reduce(v);
  if (d < 0) { r = neg(r); d = -d; }
  const g = [r[0], r[1], r[2], d].reduce(gcd);
  return g > 1 ? { v: r.map((x) => x / g), d: d / g } : { v: r, d };
};
export const div = (x, y) => (isZero(y) ? null : ratNorm({ v: mul(x, conj(y)), d: norm(y) }));
export const divmod = (x, y) => {
  const q0 = div(x, y);
  if (!q0) return null;
  const q = q0.v.map((t) => Math.round(t / q0.d));
  const r = sub(x, mul(y, q));
  return { q: reduce(q), r };
};

// ---------- text ----------
export const fmtFrac = (n, d) => {
  if (n === 0 || d === 1) return `${n}`;
  const g = gcd(n, d);
  return d / g === 1 ? `${n / g}` : `${n / g}/${d / g}`;
};
export const recipe = (v, d = 1) => {
  const r = d === 1 ? reduce(v) : v;
  return `⟨${r.map((t) => fmtFrac(t, d)).join(', ')}⟩`;
};
// friendly name: +3, |2, |²5, or a sum like +2 +|3
export const name = (v) => {
  const r = reduce(v);
  if (isZero(r)) return '0';
  const parts = [];
  r.forEach((t, i) => { if (t) parts.push(`${GLYPH[i]}${t}`); });
  return parts.join(' + ');
};
export const html = (v) => {
  const r = reduce(v);
  if (isZero(r)) return '0';
  return r.map((t, i) => (t ? `<span style="color:${ARM[i]}">${GLYPH[i]}${t}</span>` : ''))
    .filter(Boolean).join(' + ');
};
export const units = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1], [1, 0, 1], [1, 1, 0]];
export const unitName = (v) => {
  const names = ['+1', '|1', '|²1', '−1', '−|1', '−|²1'];
  const i = units.findIndex((u) => eq(u, v));
  return i < 0 ? null : names[i];
};

// Parse things like "+3", "|2", "|²5", "|^2 5", "-4" (honest minus), "<2,3,0>", "+2 |3".
export function parse(s) {
  s = s.replace(/\|\s*\^\s*2|\|\s*²/g, 'B').replace(/⟨/g, '<').replace(/⟩/g, '>').replace(/−/g, '-').trim();
  if (!s) return null;
  const re = /<\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*>|([+-]?)\s*([|B]?)\s*(\d+)/g;
  if (s.replace(re, '').replace(/[\s+]/g, '') !== '') return null;
  let total = [0, 0, 0];
  for (const m of s.matchAll(re)) {
    let t;
    if (m[1] !== undefined) t = [+m[1], +m[2], +m[3]];
    else {
      t = [0, 0, 0];
      t[m[5] === '|' ? 1 : m[5] === 'B' ? 2 : 0] = +m[6];
      if (m[4] === '-') t = neg(t);
    }
    total = [total[0] + t[0], total[1] + t[1], total[2] + t[2]];
  }
  return reduce(total);
}

// ---------- primes ----------
export function isPrimeInt(n) {
  if (n < 2) return false;
  for (let p = 2; p * p <= n; p++) if (n % p === 0) return false;
  return true;
}
// Is a+bω an Eisenstein prime?
export function isPlecPrime(v) {
  const n = norm(v);
  if (n < 2) return false;
  if (isPrimeInt(n)) return true; // norm p (p = 3 or p ≡ 1 mod 3)
  const r = Math.round(Math.sqrt(n));
  return r * r === n && isPrimeInt(r) && r % 3 === 2 && units.some((u) => eq(mul(u, [r, 0, 0]), v));
}
const mod = (a, m) => ((a % m) + m) % m;
// all six associates, as a+bω pairs
export function associatesAB(a, b) {
  const out = [];
  let x = a, y = b;
  for (let k = 0; k < 3; k++) { out.push([x, y], [-x, -y]); [x, y] = [-y, x - y]; }
  return out;
}
export const isPrimaryAB = (a, b) => mod(a, 3) === 2 && mod(b, 3) === 0;
export function primaryAB(a, b) { return associatesAB(a, b).find(([x, y]) => isPrimaryAB(x, y)) || null; }
// primary prime of norm p (p ≡ 1 mod 3): returns [a,b] with a+bω primary
export function primaryOf(p) {
  for (let b = 0; b * b <= (4 * p) / 3 + 1; b++) {
    const disc = 4 * p - 3 * b * b; // a = (b ± sqrt(disc))/2
    const s = Math.round(Math.sqrt(disc));
    if (s * s !== disc) continue;
    for (const a of [(b + s) / 2, (b - s) / 2]) if (Number.isInteger(a)) {
      const pr = primaryAB(a, b);
      if (pr) return pr;
    }
  }
  return null;
}
export function powmod(b, e, m) {
  let r = 1; b = mod(b, m);
  while (e > 0) { if (e & 1) r = Number((BigInt(r) * BigInt(b)) % BigInt(m)); b = Number((BigInt(b) * BigInt(b)) % BigInt(m)); e >>= 1; }
  return r;
}
const invmod = (a, m) => powmod(a, m - 2, m);
// colour of x mod π (π = a+bω primary of norm p): 0 red (cube), 1 green, 2 blue
export function colourTable(p) {
  const [a, b] = primaryOf(p);
  const w = mod(-a * invmod(mod(b, p), p), p); // ω ≡ -a/b mod π
  const w2 = Number((BigInt(w) * BigInt(w)) % BigInt(p));
  const e = (p - 1) / 3;
  const col = new Array(p).fill(-1);
  for (let x = 1; x < p; x++) {
    const t = powmod(x, e, p);
    col[x] = t === 1 ? 0 : t === w ? 1 : t === w2 ? 2 : -9;
  }
  return { pi: [a, b], col };
}
export function additionTable(p, col) {
  const T = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
  for (let x = 1; x < p - 1; x++) T[col[x]][col[x + 1]]++;
  return T;
}
// Factorise into primary primes (and 1-ω above 3): {unit, factors: [[recipe, exponent], ...]}
export function factor(v) {
  let x = reduce(v);
  const n = norm(x);
  if (n === 0) return null;
  const ps = []; let m = n;
  for (let p = 2; p * p <= m; p++) while (m % p === 0) { if (!ps.includes(p)) ps.push(p); m /= p; }
  if (m > 1 && !ps.includes(m)) ps.push(m);
  const out = [];
  for (const p of ps) {
    let cands;
    if (p === 3) cands = [[2, 0, 1]];
    else if (p % 3 === 2) cands = [[p, 0, 0]];
    else { const [a, b] = primaryOf(p); const pi = fromAB(a, b); cands = [pi, conj(pi)]; }
    for (const c of cands) {
      let e = 0;
      for (;;) { const q = div(x, c); if (q && q.d === 1) { x = q.v; e++; } else break; }
      if (e) out.push([c, e]);
    }
  }
  return { unit: reduce(x), factors: out };
}
export const primesMod3 = (lim, r) => { const out = []; for (let p = 7; p <= lim; p++) if (p % 3 === r && isPrimeInt(p)) out.push(p); return out; };
