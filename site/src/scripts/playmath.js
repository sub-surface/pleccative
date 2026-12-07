// The playground's arithmetic: one expression language, two number systems.
//
//  Arms  (the community's system): a number is 0 or a size on one ray  + (red)  | (green)  − (blue).
//        x + y  or  x ◎ y   the tug of war          x ⊖ y  or  x − y   separation: every z with y ◎ z = x (one or two)
//        opp(x)             the opposites of x (0 ⊖ x: two of them);   inv(x)  the one inverse for ×
//        x × y, x ÷ y       sizes multiply, turns add (the nonzero Arms numbers form a group: Axial.lean §7)
//        x ^ n              whole-number powers;  a pleccative exponent is impossible (Arms.no_exponential)
//        √x                 exactly one square root (Arms.sqrt_unique);   ∛x  three roots on +, none elsewhere
//        [a, b, c, …]       the flat sum (order-free total); also flat(…) or fair(…)
//  Plane (the Eisenstein integers and their fractions): a + b|1 with a, b fractions.
//        + − × ÷ exactly, ^ whole powers exactly, other powers / roots approximately (they leave the grid).
//        mirror(x), norm(x), snap(x) (the Arms number it snaps to), factor(x), x ◎ y = snap(x + y).
//
// Sign glyphs are multiplications by units: |7 means |1 × 7, so −|5 is a legitimate product (on the Arms it
// equals +5: two thirds of a turn plus a third).  Values are arrays, because Arms undoing and roots can have
// several answers.

const R3 = Math.sqrt(3);
const D = Math.PI / 180;
// picture convention: + at 30°, | at 270° (pointing down), − / |² at 150°
export const DIR = [[Math.cos(30 * D), Math.sin(30 * D)], [0, -1], [Math.cos(150 * D), Math.sin(150 * D)]];
import { ARMS } from '../data/palette.js'; // data/palette.toml
export const ARMCOL = ARMS;
export const GOLD = '#C79300';

const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
const isInt = (x) => Number.isInteger(x) && Math.abs(x) < 9e15;
const clean = (x) => { const r = Math.round(x); return Math.abs(x - r) < 1e-9 ? r : Math.round(x * 1e10) / 1e10; };
const fmtNum = (x) => {
  x = clean(x);
  if (Number.isInteger(x)) return String(x);
  const s = x.toFixed(4).replace(/0+$/, '').replace(/\.$/, '');
  return s;
};

// =========================================================================================== values
// Arms: {k:'A', arm, size}.   Plane: {k:'P', a, b, d, ap}  meaning (a + b·ω)/d;  ap = approximate (floats).
export const A = (arm, size) => (Math.abs(size) < 1e-12 ? { k: 'A', arm: 0, size: 0 } : { k: 'A', arm: ((arm % 3) + 3) % 3, size: clean(size) });
export function P(a, b, d = 1, ap = false) {
  if (!ap && isInt(a) && isInt(b) && isInt(d) && d !== 0) {
    if (d < 0) { a = -a; b = -b; d = -d; }
    const g = gcd(gcd(a, b), d) || 1;
    return { k: 'P', a: a / g, b: b / g, d: d / g, ap: false };
  }
  return { k: 'P', a: clean(a / d), b: clean(b / d), d: 1, ap: true };
}
const Pf = (a, b) => P(a, b, 1, true);
export const isZero = (x) => (x.k === 'A' ? x.size === 0 : x.a === 0 && x.b === 0);

// placement of an Arms number in the Plane: size r on arm i  ↦  r·ω^i   (the Arms' − sits at |²)
export function toPlane(x) {
  if (x.k === 'P') return x;
  const r = x.size;
  const ap = !Number.isInteger(r);
  if (x.arm === 0) return ap ? Pf(r, 0) : P(r, 0);
  if (x.arm === 1) return ap ? Pf(0, r) : P(0, r);
  return ap ? Pf(-r, -r) : P(-r, -r); // ω² = −1 − ω
}
// picture coordinates
export function pt(x) {
  if (x.k === 'A') return [x.size * DIR[x.arm][0], x.size * DIR[x.arm][1]];
  const a = x.a / x.d, b = x.b / x.d;
  return [a * DIR[0][0] + b * DIR[1][0], a * DIR[0][1] + b * DIR[1][1]];
}
// complex number (standard orientation, ω = e^{2πi/3})
const toC = (x) => { const p = toPlane(x); const a = p.a / p.d, b = p.b / p.d; return [a - b / 2, (b * R3) / 2]; };
const fromC = ([re, im]) => { const b = (2 * im) / R3; return Pf(re + b / 2, b); };
// size and turn (fraction of a full turn, from the red arm towards green)
export function polar(x) {
  if (x.k === 'A') return { r: x.size, t: x.size ? x.arm / 3 : null };
  const [re, im] = toC(x);
  const r = Math.hypot(re, im);
  if (r < 1e-12) return { r: 0, t: null };
  let t = Math.atan2(im, re) / (2 * Math.PI); t = ((t % 1) + 1) % 1; if (Math.abs(t - 1) < 1e-9) t = 0;
  return { r, t };
}
// from picture coordinates
export function planeFromXY(X, Y, snapToGrid = true) {
  const det = DIR[0][0] * DIR[1][1] - DIR[1][0] * DIR[0][1];
  const a = (X * DIR[1][1] - Y * DIR[1][0]) / det, b = (DIR[0][0] * Y - DIR[0][1] * X) / det;
  if (!snapToGrid) return Pf(Math.round(a * 100) / 100, Math.round(b * 100) / 100);
  // nearest lattice point: try the four corners
  let best = null, bd = Infinity;
  for (const A0 of [Math.floor(a), Math.ceil(a)]) for (const B0 of [Math.floor(b), Math.ceil(b)]) {
    const q = P(A0, B0); const [x, y] = pt(q); const dd = (x - X) ** 2 + (y - Y) ** 2;
    if (dd < bd) { bd = dd; best = q; }
  }
  return best;
}
export function armsFromXY(X, Y, snapToGrid = true) {
  let best = 0, bp = -Infinity;
  for (let i = 0; i < 3; i++) { const p = X * DIR[i][0] + Y * DIR[i][1]; if (p > bp) { bp = p; best = i; } }
  const s = Math.max(0, bp);
  return A(best, snapToGrid ? Math.round(s) : Math.round(s * 100) / 100);
}

// =========================================================================================== Arms ops
export const armsOne = A(0, 1);
export function tug(x, y) {
  if (isZero(x)) return { z: y, why: '0 changes nothing' };
  if (isZero(y)) return { z: x, why: '0 changes nothing' };
  if (x.arm === y.arm) return { z: A(x.arm, x.size + y.size), why: 'same ray: sizes add' };
  if (x.size === y.size) return { z: A(0, 0), why: 'different rays, equal sizes: they cancel' };
  const [w, l] = x.size > y.size ? [x, y] : [y, x];
  return { z: A(w.arm, w.size - l.size), why: `different rays: ${fmtNum(w.size)} beats ${fmtNum(l.size)}` };
}
// every z with y ◎ z = x
export function undo(x, y) {
  if (isZero(y)) return [x];
  if (isZero(x)) return [A(y.arm + 1, y.size), A(y.arm + 2, y.size)];
  if (x.arm === y.arm) {
    if (x.size > y.size) return [A(x.arm, x.size - y.size)];
    if (x.size === y.size) return [A(0, 0)];
    return [A(y.arm + 1, y.size - x.size), A(y.arm + 2, y.size - x.size)];
  }
  return [A(x.arm, x.size + y.size)];
}
export const armsMul = (x, y) => (isZero(x) || isZero(y) ? A(0, 0) : A(x.arm + y.arm, x.size * y.size));
export function armsInv(x) { if (isZero(x)) throw new Error('Nothing undoes × 0.'); return A(-x.arm, 1 / x.size); }
export function armsPow(x, n) {
  if (n === 0) return armsOne;
  if (n < 0) return armsPow(armsInv(x), -n);
  return A(x.arm * n, x.size ** n);
}
export const armsSqrt = (x) => A(2 * x.arm, Math.sqrt(x.size));
export function armsCbrt(x) {
  if (isZero(x)) return [x];
  if (x.arm !== 0) return [];
  const s = Math.cbrt(x.size);
  return [A(0, s), A(1, s), A(2, s)];
}
// retract a real recipe [p, q, r] onto the tripod
export function retract(v) {
  const m = [...v].sort((s, t) => s - t)[1];
  const w = v.map((t) => Math.max(t - m, 0));
  const i = w.findIndex((t) => t > 1e-12);
  return i < 0 ? A(0, 0) : A(i, w[i]);
}
export function armsVec(x) { const v = [0, 0, 0]; v[x.arm] = x.size; return v; }
export function fair(list) {
  const t = [0, 0, 0];
  for (const x of list) t[x.arm] += x.size;
  return retract(t);
}

// =========================================================================================== Plane ops
const ap2 = (x, y) => x.ap || y.ap;
export function padd(x, y) {
  if (ap2(x, y)) return Pf(x.a / x.d + y.a / y.d, x.b / x.d + y.b / y.d);
  return P(x.a * y.d + y.a * x.d, x.b * y.d + y.b * x.d, x.d * y.d);
}
export const pneg = (x) => (x.ap ? Pf(-x.a, -x.b) : P(-x.a, -x.b, x.d));
export const psub = (x, y) => padd(x, pneg(y));
export function pmul(x, y) {
  const a = x.a, b = x.b, c = y.a, e = y.b;
  const A1 = a * c - b * e, B1 = a * e + b * c - b * e;
  if (ap2(x, y) || !isInt(A1) || !isInt(B1) || !isInt(x.d * y.d)) return Pf(A1 / (x.d * y.d), B1 / (x.d * y.d));
  return P(A1, B1, x.d * y.d);
}
export const mirror = (x) => (x.k === 'A' ? A(x.arm === 0 ? 0 : 3 - x.arm, x.size) : x.ap ? Pf(x.a - x.b, -x.b) : P(x.a - x.b, -x.b, x.d));
export function pnorm(x) {
  if (x.k === 'A') return A(0, x.size * x.size);
  const n = x.a * x.a - x.a * x.b + x.b * x.b;
  return x.ap ? Pf(n, 0) : P(n, 0, x.d * x.d);
}
export function pinv(x) {
  if (isZero(x)) throw new Error('Nothing in the Plane undoes × 0.');
  const n = x.a * x.a - x.a * x.b + x.b * x.b;
  if (x.ap) return Pf((x.a - x.b) / n, -x.b / n);
  return P((x.a - x.b) * x.d, -x.b * x.d, n);
}
export const pdiv = (x, y) => pmul(x, pinv(y));
export function ppow(x, n) {
  if (n < 0) return ppow(pinv(x), -n);
  let r = P(1, 0), b = x;
  while (n > 0) { if (n & 1) r = pmul(r, b); b = pmul(b, b); n = Math.floor(n / 2); }
  return r;
}
// complex helpers for powers with a non-whole exponent, and roots (these leave the grid)
const cmul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
const cexp = ([a, b]) => [Math.exp(a) * Math.cos(b), Math.exp(a) * Math.sin(b)];
const clog = ([a, b]) => [Math.log(Math.hypot(a, b)), Math.atan2(b, a)];
export function pcpow(x, y) {
  if (isZero(x)) throw new Error('0 to a pleccative power is not defined.');
  return fromC(cexp(cmul(toC(y), clog(toC(x)))));
}
function exactify(v, target, k) {
  // if v (approx) rounds to a lattice point whose k-th power is exactly target, return it exact
  const q = P(Math.round(v.a), Math.round(v.b));
  if (!target.ap && target.d === 1) { const pw = ppow(q, k); if (pw.a === target.a && pw.b === target.b) return q; }
  return v;
}
export function proots(x, k) {
  if (isZero(x)) return [x];
  const [re, im] = toC(x);
  const r = Math.hypot(re, im) ** (1 / k), th = Math.atan2(im, re);
  const out = [];
  for (let j = 0; j < k; j++) out.push(exactify(fromC([r * Math.cos((th + 2 * Math.PI * j) / k), r * Math.sin((th + 2 * Math.PI * j) / k)]), x, k));
  return out;
}
// Plane → Arms: snap a point onto the tripod (keep the biggest colour minus the middle one)
export function snap(x) {
  if (x.k === 'A') return x;
  const a = x.a / x.d, b = x.b / x.d;
  return retract([a, b, 0]);
}
export function divmod(x, y) {
  if (x.ap || y.ap || x.d !== 1 || y.d !== 1) return null;
  const q0 = pdiv(x, y);
  if (q0.d === 1) return null;
  const q = P(Math.round(q0.a / q0.d), Math.round(q0.b / q0.d));
  return { q, r: psub(x, pmul(y, q)) };
}

// =========================================================================================== factoring
// Whole Plane numbers factor into primes in one way, up to the six signs (Plec.UniqueFactorization).
const PRIMEUNIT = [P(1, 0), P(0, 1), P(-1, -1), P(-1, 0), P(0, -1), P(1, 1)];
function isPrimeInt(n) { if (n < 2) return false; for (let p = 2; p * p <= n; p++) if (n % p === 0) return false; return true; }
function primaryOfNorm(p) {
  // a + bω of norm p (p prime, p ≡ 1 mod 3)
  for (let b = 1; b * b <= (4 * p) / 3 + 1; b++) {
    const disc = 4 * p - 3 * b * b; const r = Math.round(Math.sqrt(disc));
    if (r * r !== disc) continue;
    for (const a of [(b + r) / 2, (b - r) / 2]) if (Number.isInteger(a)) return P(a, b);
  }
  return null;
}
export function factorPlane(x) {
  if (x.ap || x.d !== 1 || isZero(x)) return null;
  let n = x.a * x.a - x.a * x.b + x.b * x.b;
  const ps = [];
  for (let p = 2; p * p <= n; p++) while (n % p === 0) { if (!ps.includes(p)) ps.push(p); n /= p; }
  if (n > 1 && !ps.includes(n)) ps.push(n);
  let y = x;
  const out = [];
  const divides = (u, v) => { const q = pdiv(u, v); return q.d === 1 ? q : null; };
  for (const p of ps) {
    let cands;
    if (p === 3) cands = [P(1, -1)];                // 1 − ω, of norm 3
    else if (p % 3 === 2) cands = [P(p, 0)];        // stays prime
    else { const pi = primaryOfNorm(p); cands = [pi, mirror(pi)]; }
    for (const c of cands) { let e = 0; for (let q = divides(y, c); q; q = divides(y, c)) { y = q; e++; } if (e) out.push([c, e]); }
  }
  return { unit: y, factors: out };
}
export function factorHTML(x) {
  const f = factorPlane(x);
  if (!f) return '';
  if (!f.factors.length) return `${fmt(x, true)} is a sign (a unit): it divides everything.`;
  const u = PRIMEUNIT.findIndex((v) => same(v, f.unit));
  const uName = ['', '|1 · ', '|²1 · ', '−1 · ', '−|1 · ', '−|²1 · '][u] || '';
  const body = f.factors.map(([c, e]) => `(${fmt(c, true)})${e > 1 ? `<sup>${e}</sup>` : ''}`).join(' · ');
  const isPrime = f.factors.length === 1 && f.factors[0][1] === 1;
  return `${fmt(x, true)} = ${uName}${body}${isPrime ? ' &nbsp;<b>prime</b>' : ''}`;
}

// =========================================================================================== formatting
const SIGNA = ['+', '|', '−'];
const SIGNP = ['+', '|', '|²'];
const span = (c, t) => `<span class="${['r', 'g', 'b'][ARMCOL.indexOf(c)] ?? ''}">${t}</span>`;
function frac(n, d) {
  if (d === 1) return fmtNum(n);
  const g = gcd(n, d);
  return d / g === 1 ? String(n / g) : `${n / g}/${d / g}`;
}
// recipe of a Plane value, smallest colour 0: [p, q, r] (numbers, possibly fractional)
export function recipeOf(x) {
  const p = toPlane(x);
  const v = [p.a, p.b, 0];
  const m = Math.min(...v);
  return { v: v.map((t) => t - m), d: p.d, ap: p.ap };
}
export function fmt(x, html = false) {
  if (x.k === 'A') {
    if (isZero(x)) return '0';
    const t = `${SIGNA[x.arm]}${fmtNum(x.size)}`;
    return html ? span(ARMCOL[x.arm], t) : t;
  }
  if (isZero(x)) return '0';
  const { v, d } = recipeOf(x);
  const nz = v.map((t, i) => [t, i]).filter(([t]) => Math.abs(t) > 1e-12);
  // an honest negative of one colour reads better as −k, −|k, −|²k
  if (nz.length === 2 && Math.abs(nz[0][0] - nz[1][0]) < 1e-12) {
    const miss = [0, 1, 2].find((i) => !nz.some(([, j]) => j === i));
    const c = x.ap ? fmtNum(nz[0][0]) : frac(nz[0][0], d);
    const t = `−${SIGNP[miss] === '+' ? '' : SIGNP[miss]}${c}`;
    return (x.ap ? '≈ ' : '') + (html ? `${span(ARMCOL[miss], t)}` : t);
  }
  const parts = nz.map(([t, i]) => {
    const c = x.ap ? fmtNum(t) : frac(t, d);
    const s = `${SIGNP[i]}${c}`;
    return html ? span(ARMCOL[i], s) : s;
  });
  return (x.ap ? '≈ ' : '') + parts.join(' + ');
}
// operand form: a sum gets brackets
export function fmtP(x, html = false) {
  const t = fmt(x);
  return t.includes(' + ') || t.startsWith('≈') || t.startsWith('−') ? `(${fmt(x, html)})` : fmt(x, html);
}
// as a literal that the parser reads back (for dragging handles)
export function literal(x) {
  if (x.k === 'A') return isZero(x) ? '0' : `${SIGNA[x.arm]}${fmtNum(x.size)}`;
  const { v, d } = recipeOf(x);
  const nz = v.filter((t) => Math.abs(t) > 1e-12).length;
  if (nz === 0) return '0';
  if (nz === 1 && d === 1) { const i = v.findIndex((t) => Math.abs(t) > 1e-12); return `${SIGNP[i]}${fmtNum(v[i])}`; }
  return `⟨${v.map((t) => (x.ap ? fmtNum(t) : frac(t, d))).join(',')}⟩`;
}
export function describe(x) {
  const { r, t } = polar(x);
  const out = {};
  out.size = r;
  out.turn = t;
  if (x.k === 'P') {
    { const A0 = x.ap ? fmtNum(x.a) : frac(x.a, x.d), B0 = x.ap ? fmtNum(Math.abs(x.b)) : frac(Math.abs(x.b), x.d);
      out.ab = `${A0.replace('-', '−')} ${x.b < 0 ? '−' : '+'} ${B0}|1`; }
    const n = pnorm(x);
    out.norm = n.ap ? fmtNum(n.a) : frac(n.a, n.d);
    if (x.ap) { const [re, im] = toC(x); out.complex = `${fmtNum(re)} ${im < 0 ? '−' : '+'} ${fmtNum(Math.abs(im))}i`; }
    out.recipe = (() => { const { v, d, ap } = recipeOf(x); return `⟨${v.map((s) => (ap ? fmtNum(s) : frac(s, d))).join(', ')}⟩`; })();
  }
  return out;
}
export const turnName = (t) => {
  if (t === null || t === undefined) return '—';
  const k = Math.round(t * 6);
  if (Math.abs(t * 6 - k) < 1e-6) return ['no turn', 'a sixth of a turn', 'a third of a turn', 'half a turn', 'two thirds of a turn', 'five sixths of a turn'][k % 6];
  return `${fmtNum(t * 360)}°`;
};
export const sizeName = (r) => {
  const s = clean(r);
  if (Number.isInteger(s)) return String(s);
  const sq = clean(s * s);
  if (Number.isInteger(sq) && sq < 10000) return `√${sq}`;
  return fmtNum(s);
};

// =========================================================================================== parser
// tokens: num, recipe, ident, op ( + - * / ^ @ ( ) , | B )
function tokenize(src) {
  const s = src.replace(/−/g, '-').replace(/[×·]/g, '*').replace(/÷/g, '/').replace(/◎/g, '@').replace(/⊖/g, '~')
    .replace(/⟨/g, '<').replace(/⟩/g, '>');
  const out = [];
  let i = 0;
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; continue; }
    const start = i;
    if (c === '|') {
      // |²  |^2  |2 (the last is green 2, handled by the number that follows)
      if (s[i + 1] === '²') { out.push({ t: 'B', s: start, e: i + 2 }); i += 2; continue; }
      const m = s.slice(i).match(/^\|\s*\^\s*2/);
      if (m) { out.push({ t: 'B', s: start, e: i + m[0].length }); i += m[0].length; continue; }
      out.push({ t: '|', s: start, e: i + 1 }); i++; continue;
    }
    if (c === '√' || c === '∛') { out.push({ t: 'id', v: c === '√' ? 'sqrt' : 'cbrt', s: start, e: i + 1 }); i++; continue; }
    if (c === '²' || c === '³') { out.push({ t: '^', s: start, e: i }); out.push({ t: 'num', v: c === '²' ? 2 : 3, s: start, e: i + 1, sup: true }); i++; continue; }
    if (/[\d.]/.test(c)) {
      const m = s.slice(i).match(/^(\d+\.?\d*|\.\d+)(\/\d+)?/);
      let v = parseFloat(m[1]); let den = 1;
      if (m[2]) den = parseInt(m[2].slice(1), 10);
      out.push({ t: 'num', v, den, s: start, e: i + m[0].length }); i += m[0].length; continue;
    }
    if (c === '<') {
      const m = s.slice(i).match(/^<\s*(-?[\d./]+)\s*,\s*(-?[\d./]+)\s*,\s*(-?[\d./]+)\s*>/);
      if (!m) throw new Error('A recipe looks like ⟨2, 3, 0⟩.');
      const f = (t) => { const [n, d] = t.split('/'); return { n: parseFloat(n), d: d ? parseInt(d, 10) : 1 }; };
      out.push({ t: 'recipe', v: [f(m[1]), f(m[2]), f(m[3])], s: start, e: i + m[0].length }); i += m[0].length; continue;
    }
    if (/[a-zω]/i.test(c)) {
      const m = s.slice(i).match(/^[a-zω]+/i);
      const w = m[0].toLowerCase();
      if (w === 'w' || w === 'ω') out.push({ t: '|', s: start, e: i + m[0].length });
      else out.push({ t: 'id', v: w, s: start, e: i + m[0].length });
      i += m[0].length; continue;
    }
    if ('+-*/^@~(),[]'.includes(c)) { out.push({ t: c, s: start, e: i + 1 }); i++; continue; }
    throw new Error(`I don’t know the symbol “${c}”.`);
  }
  return out;
}

const FUNCS = ['sqrt', 'cbrt', 'mirror', 'conj', 'norm', 'snap', 'fair', 'flat', 'factor', 'inv', 'opp', 'size', 'abs', 'n'];
// Sign glyphs belong to their number: |2^3 = (|2)^3.  The Plane's honest minus keeps the school
// convention −2^2 = −(2^2); on the Arms − is a ray, so −2^2 = (−2)^2.
export function parse(src, mode = 'plane') {
  const toks = tokenize(src);
  let p = 0;
  const peek = () => toks[p];
  const take = (t) => { const k = toks[p]; if (!k || (t && k.t !== t)) throw new Error(t ? `Expected “${t}”.` : 'Unexpected end.'); p++; return k; };
  function expr() {
    let l = term();
    while (peek() && ['+', '-', '@', '~'].includes(peek().t)) { const op = take().t; const r = term(); l = { k: 'bin', op, l, r, s: l.s, e: r.e }; }
    return l;
  }
  function term() {
    let l = unary();
    for (;;) {
      const k = peek();
      if (k && ['*', '/'].includes(k.t)) { const op = take().t; const r = unary(); l = { k: 'bin', op, l, r, s: l.s, e: r.e }; continue; }
      // implicit multiplication: 2(1+|1), (…)(…), 3 sqrt(2)
      if (k && (k.t === '(' || k.t === 'id' || k.t === 'recipe')) { const r = unary(); l = { k: 'bin', op: '*', l, r, s: l.s, e: r.e, implicit: true }; continue; }
      return l;
    }
  }
  function unary() {
    const k = peek();
    if (k && ['-', '+', '|', 'B'].includes(k.t)) {
      // a literal: prefix glyphs directly followed by a number, and no power after it
      let q = p; const prefs = [];
      while (toks[q] && ['-', '+', '|', 'B'].includes(toks[q].t)) prefs.push(toks[q++].t);
      const glued = prefs.every((g) => g !== '-' || mode === 'arms');
      if (toks[q] && toks[q].t === 'num' && (glued || !(toks[q + 1] && toks[q + 1].t === '^'))) {
        const n = toks[q]; p = q + 1;
        const lit = { k: 'lit', prefs, num: n, s: k.s, e: n.e };
        if (peek() && peek().t === '^') { take(); const ex = unary(); return { k: 'bin', op: '^', l: lit, r: ex, s: lit.s, e: ex.e }; }
        return lit;
      }
      take();
      const a = unary();
      return { k: 'un', op: k.t, a, s: k.s, e: a.e };
    }
    return power();
  }
  function power() {
    const b = atom();
    if (peek() && peek().t === '^') { take(); const ex = unary(); return { k: 'bin', op: '^', l: b, r: ex, s: b.s, e: ex.e }; }
    return b;
  }
  function atom() {
    const k = take();
    if (k.t === 'num') return { k: 'lit', prefs: [], num: k, s: k.s, e: k.e };
    if (k.t === 'recipe') return { k: 'recipe', v: k.v, s: k.s, e: k.e };
    if (k.t === '(') { const x = expr(); const c = take(')'); return { ...x, paren: true, ps: k.s, pe: c.e }; }
    if (k.t === '[') {
      // the community's flat sum: [x, y, z] totals every ray at once
      const args = [expr()];
      while (peek() && peek().t === ',') { take(','); args.push(expr()); }
      const c = take(']');
      return { k: 'fn', f: 'fair', args, s: k.s, e: c.e };
    }
    if (k.t === 'id') {
      if (!FUNCS.includes(k.v)) throw new Error(`Unknown word “${k.v}”. Try sqrt, cbrt, inv, opp, mirror, norm, snap, factor, or [a, b, c] for a flat sum.`);
      if (peek() && peek().t === '(') {
        take('(');
        const args = [expr()];
        while (peek() && peek().t === ',') { take(','); args.push(expr()); }
        const c = take(')');
        return { k: 'fn', f: k.v === 'flat' ? 'fair' : k.v, args, s: k.s, e: c.e };
      }
      const a = unary();
      return { k: 'fn', f: k.v === 'flat' ? 'fair' : k.v, args: [a], s: k.s, e: a.e };
    }
    throw new Error(k.t === ')' ? 'Unmatched “)”.' : `Unexpected “${k.t}”.`);
  }
  if (!toks.length) return null;
  const tree = expr();
  if (p < toks.length) throw new Error(`Unexpected “${toks[p].t === 'num' ? toks[p].v : toks[p].t}”.`);
  return tree;
}

// =========================================================================================== evaluation
const uniq = (xs) => {
  const out = [];
  for (const x of xs) if (!out.some((y) => same(x, y))) out.push(x);
  return out;
};
export function same(x, y) {
  if (x.k !== y.k) return false;
  if (x.k === 'A') return (isZero(x) && isZero(y)) || (x.arm === y.arm && Math.abs(x.size - y.size) < 1e-9);
  return Math.abs(x.a / x.d - y.a / y.d) < 1e-9 && Math.abs(x.b / x.d - y.b / y.d) < 1e-9;
}
const opName = { '+': '+', '-': '−', '~': '⊖', '*': '×', '/': '÷', '^': '^', '@': '◎' };

export function evaluate(src, mode) {
  const tree = parse(src, mode);
  if (!tree) return null;
  const steps = [];
  const notes = new Set();
  const unitOf = (g) => (mode === 'arms'
    ? (g === '|' ? A(1, 1) : A(2, 1))
    : (g === '|' ? P(0, 1) : g === 'B' ? P(-1, -1) : P(-1, 0)));
  const num = (n) => {
    const v = n.v / (n.den || 1);
    if (mode === 'arms') return A(0, v);
    if (Number.isInteger(n.v) && (n.den || 1) >= 1) return P(n.v, 0, n.den || 1);
    return Pf(v, 0);
  };
  const lift = (x) => (mode === 'plane' ? toPlane(x) : x);
  const step = (node, text, html, why, draw) => steps.push({ text, html, why, draw, s: node.s, e: node.e });

  function ev(n) {
    if (n.k === 'lit') {
      // The Arms' rule: one sign each. "−|5" is not an Arms number (the community: "−|5 means nothing"),
      // so refuse it, and offer the product it is probably meant as.
      if (mode === 'arms' && n.prefs.length > 1) {
        const g = (t) => ({ '+': '+', '-': '−', '|': '|', B: '−' })[t];
        const numText = src.slice(n.num.s, n.e);
        const fix = n.prefs.slice(0, -1).map((t) => `${g(t)}1 × `).join('') + g(n.prefs[n.prefs.length - 1]) + numText;
        const x = n.prefs.reduceRight((acc, t) => (t === '+' ? acc : armsMul(unitOf(t), acc)), num(n.num));
        throw Object.assign(new Error(`One sign each on the Arms: “${src.slice(n.s, n.e)}” is not a number. If you mean a product, ${fix} = ${fmt(x)}.`),
          { fix: { s: n.s, e: n.e, text: fix } });
      }
      // |² is Plane notation. On the Arms the blue ray is −, so refuse |²5 and offer −5.
      if (mode === 'arms' && n.prefs[0] === 'B') {
        const text = src.slice(n.s, n.e);
        const fix = text.replace(/\|\s*(²|\^\s*2)\s*/, '−');
        throw Object.assign(new Error(`On the Arms the blue ray is written −: did you mean ${fix}? (|² is the Plane’s notation, where minus means something else.)`),
          { fix: { s: n.s, e: n.e, text: fix } });
      }
      let x = num(n.num);
      for (let i = n.prefs.length - 1; i >= 0; i--) {
        const g = n.prefs[i];
        if (g === '+') continue;
        if (mode === 'plane' && g === '-') x = pneg(x);
        else x = mode === 'arms' ? armsMul(unitOf(g), x) : pmul(unitOf(g), x);
      }
      return [x];
    }
    if (n.k === 'recipe') {
      if (mode === 'arms') {
        const v = n.v.map((q) => q.n / q.d);
        const z = retract(v);
        notes.add('A recipe on the Arms is snapped onto the rays: subtract the middle colour.');
        return [z];
      }
      const den = n.v.reduce((acc, q) => acc * q.d / gcd(acc, q.d), 1);
      const ints = n.v.map((q) => (q.n * den) / q.d);
      if (ints.every(Number.isInteger)) return [P(ints[0] - ints[2], ints[1] - ints[2], den)];
      return [Pf((ints[0] - ints[2]) / den, (ints[1] - ints[2]) / den)];
    }
    if (n.k === 'un') {
      if (mode === 'arms' && n.op !== '+') {
        // a sign in front of a bracket or a function: also not an Arms number; offer the product
        const g = ({ '-': '−', '|': '|', B: '−' })[n.op];
        const inner = src.slice(n.a.ps ?? n.a.s, n.a.pe ?? n.a.e);
        const wrapped = n.a.paren || n.a.k === 'lit' || n.a.k === 'fn' ? inner : `(${inner})`;
        throw Object.assign(new Error(`One sign each on the Arms: a sign belongs to a size, not to “${inner}”. To turn it, multiply: ${g}1 × ${wrapped}.`),
          { fix: { s: n.s, e: n.a.pe ?? n.e, text: `${g}1 × ${wrapped}` } });
      }
      const xs = ev(n.a);
      return uniq(xs.map((x) => {
        let z;
        if (n.op === '+') z = x;
        else if (mode === 'plane' && n.op === '-') z = pneg(lift(x));
        else z = mode === 'arms' ? armsMul(unitOf(n.op), x) : pmul(unitOf(n.op), lift(x));
        if (n.op !== '+') step(n, `${n.op === 'B' ? '|²' : n.op === '-' ? '−' : n.op}(${fmt(x)}) = ${fmt(z)}`,
          `${n.op === 'B' ? '|²' : n.op === '-' ? '−' : n.op}(${fmt(x, true)}) = ${fmt(z, true)}`,
          mode === 'plane' && n.op === '-' ? 'half a turn' : 'a sign multiplies: it turns', { kind: 'mul', x: mode === 'arms' ? unitOf(n.op) : unitOf(n.op), y: x, z });
        return z;
      }));
    }
    if (n.k === 'fn') {
      const args = n.args.map(ev);
      const f = n.f;
      const one = (fn) => uniq(args[0].flatMap((x) => fn(x)));
      if (f === 'fair') {
        // an argument with two values (say a separation) gives one flat sum for each choice
        const combos = args.reduce((acc, a) => acc.flatMap((c) => a.map((x) => [...c, x])), [[]]);
        if (combos.length > 81) throw new Error('Too many possibilities to show.');
        return uniq(combos.map((flat) => {
          const z = mode === 'plane' ? toPlane(snap(flat.map(lift).reduce(padd))) : fair(flat.map((x) => (x.k === 'A' ? x : snap(x))));
          step(n, `[${flat.map((x) => fmt(x)).join(', ')}] = ${fmt(z)}`, `[${flat.map((x) => fmt(x, true)).join(', ')}] = ${fmt(z, true)}`,
            mode === 'plane' ? 'add everything in the Plane, snap once' : 'total each ray, take off the middle total', { kind: 'fair', xs: flat, z });
          return z;
        }));
      }
      return one((x) => {
        let zs;
        let why = '';
        if (f === 'sqrt') {
          if (mode === 'arms') { zs = [armsSqrt(x)]; why = 'exactly one square root: halve the turn the only way that works'; notes.add('Every Arms number has exactly one square root (Arms.sqrt_unique). So √(xy) = √x √y holds on the Arms.'); }
          else { zs = proots(lift(x), 2); why = 'two square roots, half a turn apart'; }
        } else if (f === 'cbrt') {
          if (mode === 'arms') {
            zs = armsCbrt(x);
            why = zs.length === 3 ? 'three cube roots, one on each ray' : zs.length === 1 ? '' : 'no cube root: every cube lies on the + ray';
            if (!zs.length) notes.add('Every Arms cube lies on the + ray (Arms.cube_arms), so | and − numbers have no cube roots.');
          } else { zs = proots(lift(x), 3); why = 'three cube roots, a third of a turn apart'; }
        } else if (f === 'mirror' || f === 'conj') { zs = [mirror(lift(x))]; why = 'swap | and |²'; }
        else if (f === 'norm' || f === 'n') { zs = [pnorm(lift(x))]; why = 'the size squared'; }
        else if (f === 'size' || f === 'abs') { const r = polar(x).r; zs = [mode === 'arms' ? A(0, r) : Pf(r, 0)]; why = 'the distance from 0'; }
        else if (f === 'snap') { zs = [mode === 'plane' ? toPlane(snap(lift(x))) : snap(x)]; why = 'slide back onto the tripod'; }
        else if (f === 'inv') { zs = [mode === 'arms' ? armsInv(x) : pinv(lift(x))]; why = 'the one inverse for ×: undo the size, turn back'; }
        else if (f === 'opp') {
          if (mode === 'arms') { zs = undo(A(0, 0), x); why = zs.length === 2 ? 'two opposites: either other ray, the same size' : '0 is its own opposite'; }
          else { zs = [pneg(lift(x))]; why = 'exactly one opposite: half a turn'; }
        }
        else if (f === 'factor') {
          const y = lift(x);
          if (mode !== 'plane' || y.ap || y.d !== 1) throw new Error('factor works on whole Plane numbers.');
          zs = [y]; why = 'into primes, in one way up to the six signs';
          step(n, `factor(${fmt(y)})`, factorHTML(y), why, { kind: 'factor', x: y });
          return zs;
        }
        step(n, `${f}(${fmt(x)}) = ${zs.length ? zs.map((z) => fmt(z)).join(', ') : 'nothing'}`,
          `${f === 'sqrt' ? '√' : f === 'cbrt' ? '∛' : f}(${fmt(x, true)}) = ${zs.length ? zs.map((z) => fmt(z, true)).join(', ') : '<i>no answer</i>'}`, why, { kind: f, x, zs });
        return zs;
      });
    }
    if (n.k === 'bin') {
      const ls = ev(n.l), rs = ev(n.r);
      const out = [];
      for (const x0 of ls) for (const y0 of rs) {
        let zs, why = '', kind = n.op;
        if (mode === 'arms') {
          const x = x0.k === 'A' ? x0 : snap(x0), y = y0.k === 'A' ? y0 : snap(y0);
          if (n.op === '+' || n.op === '@') { const r = tug(x, y); zs = [r.z]; why = r.why; kind = 'tug'; }
          else if (n.op === '-' || n.op === '~') { zs = undo(x, y); why = zs.length === 2 ? 'separation, two answers: either other ray pulls it back' : 'separation: one answer'; kind = 'undo'; }
          else if (n.op === '*') { zs = [armsMul(x, y)]; why = 'sizes multiply, turns add'; kind = 'mul'; }
          else if (n.op === '/') { zs = [armsMul(x, armsInv(y))]; why = 'sizes divide, turns subtract'; kind = 'div'; }
          else if (n.op === '^') {
            if (y.arm !== 0 && !isZero(y)) throw new Error('The Arms have no pleccative powers: no rule can turn ◎ into × (Arms.no_exponential).');
            if (!Number.isInteger(y.size)) {
              if (Math.abs(y.size - 0.5) < 1e-12) { zs = [armsSqrt(x)]; why = 'x^½ is the one square root'; }
              else throw new Error('On the Arms use whole-number powers (or √, ∛).');
            } else { zs = [armsPow(x, y.size)]; why = `the turn ×${y.size}, the size to the ${y.size}`; }
            kind = 'pow';
          }
        } else {
          const x = lift(x0), y = lift(y0);
          if (n.op === '+') { zs = [padd(x, y)]; why = 'walk one arrow, then the other'; kind = 'add'; }
          else if (n.op === '-' || n.op === '~') { zs = [psub(x, y)]; why = 'exactly one answer'; kind = 'sub'; }
          else if (n.op === '*') { zs = [pmul(x, y)]; why = 'sizes multiply, turns add'; kind = 'mul'; }
          else if (n.op === '/') { zs = [pdiv(x, y)]; why = 'sizes divide, turns subtract'; kind = 'div'; }
          else if (n.op === '@') { zs = [toPlane(snap(padd(x, y)))]; why = 'the Arms’ tug: add in the Plane, then snap'; kind = 'tug'; }
          else if (n.op === '^') {
            if (!y.ap && y.b === 0 && y.d === 1) { zs = [ppow(x, y.a)]; why = 'whole power: repeat the turn'; }
            else { zs = [pcpow(x, y)]; why = 'a pleccative power leaves the grid (principal value)'; notes.add('A power with a fractional or pleccative exponent is computed with the complex logarithm (principal value). Chapter 8.'); }
            kind = 'pow';
          }
        }
        const z = zs;
        const trivial = kind === 'add' && z.length === 1 && fmt(z[0]) === `${fmt(x0)} + ${fmt(y0)}`;
        step(n, `${fmtP(x0)} ${opName[n.op]} ${fmtP(y0)} = ${z.length ? z.map((t) => fmt(t)).join(' or ') : 'nothing'}`,
          `${fmtP(x0, true)} ${opName[n.op]} ${fmtP(y0, true)} = ${z.map((t) => fmt(t, true)).join(' <span class="or">or</span> ')}`, why,
          { kind, x: x0, y: y0, zs: z });
        if (trivial) steps[steps.length - 1].trivial = true;
        out.push(...z);
      }
      if (out.length > 81) throw new Error('Too many possibilities to show.');
      return uniq(out);
    }
    throw new Error('Cannot evaluate that.');
  }
  const values = ev(tree);
  return { tree, values, steps, notes: [...notes] };
}

// The draggable operands of an expression: the literal leaves of the top operation.
export function handles(tree) {
  if (!tree) return [];
  const lit = (n) => n && (n.k === 'lit' || n.k === 'recipe');
  if (lit(tree)) return [{ node: tree, role: 'x' }];
  if (tree.k === 'bin' || tree.k === 'un' || tree.k === 'fn') {
    const kids = tree.k === 'bin' ? [tree.l, tree.r] : tree.k === 'un' ? [tree.a] : tree.args;
    return kids.map((n, i) => (lit(n) ? { node: n, role: i === 0 ? 'x' : 'y' } : null)).filter(Boolean);
  }
  return [];
}
