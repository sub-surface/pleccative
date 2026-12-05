// The Arms: the community's three-sign system.  A number is 0 or a size on one ray: + (red), | (green), - (blue).
// Combining (◎) is the tug of war; multiplying multiplies sizes and adds turns (+, |, - are 0, 1/3, 2/3 of a turn).
// The blue sign is written '-' as the community does.  It is NOT the Plane's |²: it sits at the same point,
// but cancels +1 when combining (like minus) and is two thirds of a turn when multiplying (like |²).

import { SCREEN } from '../data/palette.js'; // data/palette.toml
export const COL = { r: SCREEN.red, g: SCREEN.green, b: SCREEN.blue, gold: SCREEN.gold, ink: SCREEN.ink, faint: '#e4e4e7', soft: '#5f5f66' };
export const ARMCOL = [COL.r, COL.g, COL.b];
export const SIGN = ['+', '|', '−'];
const D = Math.PI / 180;
export const DIR = [[Math.cos(30 * D), Math.sin(30 * D)], [0, -1], [Math.cos(150 * D), Math.sin(150 * D)]];

export const ZERO = { arm: 0, size: 0 };
const clean = (s) => Math.round(s * 1e9) / 1e9;
export const num = (arm, size) => (size === 0 ? ZERO : { arm: ((arm % 3) + 3) % 3, size: clean(size) });
export const isZero = (x) => x.size === 0;
export const same = (x, y) => (isZero(x) && isZero(y)) || (x.arm === y.arm && x.size === y.size);

/** Parse '+5', '5', '|7', '-3', '−3', '0', '|2.5'. Returns a number or throws. */
export function parse(t) {
  const s = String(t).trim().replace(/\s+/g, '').replace('−', '-');
  const m = s.match(/^([+|-]?)(\d+(?:\.\d+)?|\.\d+)$/);
  if (!m) throw new Error(`“${t}” is not an Arms number. Write +5, |7 or −3 (one sign each).`);
  const arm = m[1] === '|' ? 1 : m[1] === '-' ? 2 : 0;
  return num(arm, parseFloat(m[2]));
}
export const show = (x) => (isZero(x) ? '0' : `${SIGN[x.arm]}${x.size}`);
export const html = (x) => (isZero(x) ? '0' : `<span style="color:${ARMCOL[x.arm]}">${SIGN[x.arm]}${x.size}</span>`);

/** The tug of war, with a one-line reason. */
export function combine(x, y) {
  if (isZero(x)) return { z: y, why: '0 changes nothing.' };
  if (isZero(y)) return { z: x, why: '0 changes nothing.' };
  if (x.arm === y.arm) return { z: num(x.arm, x.size + y.size), why: `Same ray: the sizes add, ${x.size} + ${y.size}.` };
  if (x.size === y.size) return { z: ZERO, why: 'Different rays, equal sizes: they cancel.' };
  const [w, l] = x.size > y.size ? [x, y] : [y, x];
  return { z: num(w.arm, w.size - l.size), why: `Different rays pull apart: ${w.size} beats ${l.size} by ${clean(w.size - l.size)}, on the ${SIGN[w.arm]} ray.` };
}

/** Every z with y ◎ z = x (one or two of them). */
export function undo(x, y) {
  const out = [];
  if (isZero(y)) return [x];
  if (isZero(x)) return [num(y.arm + 1, y.size), num(y.arm + 2, y.size)];
  if (x.arm === y.arm) {
    if (x.size > y.size) return [num(x.arm, x.size - y.size)];
    if (x.size === y.size) return [ZERO];
    // pull y down to x: any other ray, size y - x
    return [num(y.arm + 1, y.size - x.size), num(y.arm + 2, y.size - x.size)];
  }
  // x on another ray: z must be on x's ray and beat y by x.size
  out.push(num(x.arm, x.size + y.size));
  return out;
}

export const multiply = (x, y) => (isZero(x) || isZero(y) ? ZERO : num(x.arm + y.arm, x.size * y.size));

/** The fair (order-free) total: total each sign, take the smallest total off all three, then tug. */
export function fairTotal(list) {
  const t = [0, 0, 0];
  for (const x of list) t[x.arm] += x.size;
  const m = Math.min(...t);
  const left = t.map((v) => clean(v - m));
  const a = num(0, left[0]), b = num(1, left[1]), c = num(2, left[2]);
  return { totals: t.map(clean), least: clean(m), left, z: combine(combine(a, b).z, c).z };
}

/** Every pairing order for three numbers (to show that brackets matter). */
export function bracketings(a, b, c) {
  return [
    { s: `(${show(a)} ◎ ${show(b)}) ◎ ${show(c)}`, z: combine(combine(a, b).z, c).z },
    { s: `${show(a)} ◎ (${show(b)} ◎ ${show(c)})`, z: combine(a, combine(b, c).z).z },
    { s: `(${show(a)} ◎ ${show(c)}) ◎ ${show(b)}`, z: combine(combine(a, c).z, b).z },
  ];
}

// ------------------------------------------------------------------ drawing
export const pt = (x) => [x.size * DIR[x.arm][0], x.size * DIR[x.arm][1]];

export function drawScene(cv, { x, y, z, mode }) {
  const dpr = window.devicePixelRatio || 1;
  const W = cv.clientWidth, H = cv.clientHeight;
  cv.width = W * dpr; cv.height = H * dpr;
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const pts = [x, y, z].filter(Boolean).map(pt);
  let ext = 4;
  if (mode === 'combine' && x && y) { const s = pt(x), t = pt(y); pts.push([s[0] + t[0], s[1] + t[1]]); }
  for (const [a, b] of pts) ext = Math.max(ext, Math.hypot(a, b) * 1.15);
  const k = (Math.min(W, H) / 2 - 18) / ext;
  const X = (p) => W / 2 + p[0] * k, Y = (p) => H / 2 - p[1] * k;
  // faint triangular grid
  g.strokeStyle = '#ececee'; g.lineWidth = 1;
  const step = ext > 40 ? 10 : ext > 15 ? 5 : 1;
  for (const ang of [90, 30, 150]) {
    const dx = Math.cos(ang * D), dy = Math.sin(ang * D), nx = -dy, ny = dx;
    for (let i = -Math.ceil(ext * 1.3 / step); i <= Math.ceil(ext * 1.3 / step); i++) {
      const o = i * step * 0.8660254;
      g.beginPath();
      g.moveTo(X([nx * o - dx * ext * 2, 0]), Y([0, ny * o - dy * ext * 2]));
      g.lineTo(X([nx * o + dx * ext * 2, 0]), Y([0, ny * o + dy * ext * 2]));
      g.stroke();
    }
  }
  // arms with ticks
  for (let a = 0; a < 3; a++) {
    g.strokeStyle = ARMCOL[a]; g.lineWidth = 2.4; g.lineCap = 'round';
    g.beginPath(); g.moveTo(X([0, 0]), Y([0, 0])); g.lineTo(X([DIR[a][0] * ext, 0]), Y([0, DIR[a][1] * ext])); g.stroke();
    g.lineWidth = 1; g.strokeStyle = '#00000044';
    const tick = ext > 40 ? 10 : ext > 15 ? 5 : 1;
    for (let s = tick; s < ext; s += tick) {
      const c = [DIR[a][0] * s, DIR[a][1] * s], n = [-DIR[a][1] * 0.12 * ext / 8, DIR[a][0] * 0.12 * ext / 8];
      g.beginPath(); g.moveTo(X([c[0] - n[0], 0]), Y([0, c[1] - n[1]])); g.lineTo(X([c[0] + n[0], 0]), Y([0, c[1] + n[1]])); g.stroke();
    }
    g.fillStyle = ARMCOL[a]; g.font = 'italic 15px Pagella, Palatino, serif';
    g.fillText(SIGN[a], X([DIR[a][0] * ext * 0.95, 0]) + 6, Y([0, DIR[a][1] * ext * 0.95]) - 6);
  }
  const dot = (p, c, r = 5.5, open = false) => {
    g.beginPath(); g.arc(X(p), Y(p), r, 0, 7);
    if (open) { g.fillStyle = '#fff'; g.fill(); g.lineWidth = 2; g.strokeStyle = c; g.stroke(); }
    else { g.fillStyle = c; g.fill(); }
  };
  const label = (p, t, c) => { g.fillStyle = c; g.font = '15px Pagella, Palatino, serif'; g.fillText(t, X(p) + 8, Y(p) - 8); };
  if (mode === 'combine' && x && y && !isZero(x) && !isZero(y)) {
    const s = pt(x), t = pt(y), sum = [s[0] + t[0], s[1] + t[1]];
    g.setLineDash([4, 4]); g.strokeStyle = COL.gold; g.lineWidth = 1.3;
    g.beginPath(); g.moveTo(X(s), Y(s)); g.lineTo(X(sum), Y(sum)); g.lineTo(X(t), Y(t)); g.stroke(); g.setLineDash([]);
    if (z && Math.hypot(sum[0] - pt(z)[0], sum[1] - pt(z)[1]) > 1e-6) {
      const e = pt(z);
      g.strokeStyle = COL.gold; g.lineWidth = 2.2; g.beginPath(); g.moveTo(X(sum), Y(sum)); g.lineTo(X(e), Y(e)); g.stroke();
      const ang = Math.atan2(Y(e) - Y(sum), X(e) - X(sum));
      g.beginPath(); g.moveTo(X(e), Y(e));
      g.lineTo(X(e) - 10 * Math.cos(ang - 0.4), Y(e) - 10 * Math.sin(ang - 0.4));
      g.lineTo(X(e) - 10 * Math.cos(ang + 0.4), Y(e) - 10 * Math.sin(ang + 0.4)); g.closePath(); g.fillStyle = COL.gold; g.fill();
    }
    dot(sum, COL.gold, 5, true);
  }
  if (mode === 'multiply' && x && z && !isZero(x) && !isZero(z)) {
    // arc showing the turn from x to z
    g.strokeStyle = COL.gold; g.lineWidth = 1.8;
    const r = Math.max(x.size, 1) * k * 0.55, a0 = -Math.atan2(DIR[x.arm][1], DIR[x.arm][0]);
    const steps = ((z.arm - x.arm) % 3 + 3) % 3;
    if (steps) { g.beginPath(); g.arc(W / 2, H / 2, r, a0, a0 + steps * 2 * Math.PI / 3, false); g.stroke(); }
  }
  g.fillStyle = COL.ink; g.beginPath(); g.arc(W / 2, H / 2, 3.5, 0, 7); g.fill();
  if (x && !isZero(x)) { dot(pt(x), ARMCOL[x.arm]); label(pt(x), 'x', ARMCOL[x.arm]); }
  if (y && !isZero(y)) { dot(pt(y), ARMCOL[y.arm]); label(pt(y), 'y', ARMCOL[y.arm]); }
  if (z && !isZero(z)) { dot(pt(z), COL.ink, 7, true); dot(pt(z), ARMCOL[z.arm], 4); }
}
