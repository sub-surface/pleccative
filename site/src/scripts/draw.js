// Canvas helpers shared by the toys. Coordinates: math units, y up; the red arm at 30°.
import { xy, ARM, COL } from './plec.js';

export function setup(canvas) {
  const dpr = window.devicePixelRatio || 1;
  const r = canvas.getBoundingClientRect();
  canvas.width = Math.round(r.width * dpr);
  canvas.height = Math.round(r.height * dpr);
  const ctx = canvas.getContext('2d');
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  return { ctx, w: r.width, h: r.height };
}

export function view(w, h, scale, cx = w / 2, cy = h / 2) {
  return {
    scale,
    S: ([x, y]) => [cx + x * scale, cy - y * scale],
    inv: (X, Y) => [(X - cx) / scale, (cy - Y) / scale],
  };
}

export const P = (v) => xy(v); // recipe -> point

// turn t (fraction of a circle, clockwise from the red arm) -> canvas angle (canvas y is down)
export const canvasAngle = (t) => -((30 - 360 * t) * Math.PI) / 180;

export function clear(ctx, w, h) {
  ctx.clearRect(0, 0, w, h);
}

export function lattice(ctx, V, R, colour = COL.faint) {
  ctx.fillStyle = colour;
  for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) {
    const [X, Y] = V.S(xy([a, b, 0]));
    ctx.beginPath(); ctx.arc(X, Y, 1.6, 0, 2 * Math.PI); ctx.fill();
  }
}

export function arms(ctx, V, len, { labels = true, width = 2, alpha = 1 } = {}) {
  ctx.save(); ctx.globalAlpha = alpha;
  for (let i = 0; i < 3; i++) {
    const e = [0, 0, 0]; e[i] = len;
    const [X0, Y0] = V.S([0, 0]); const [X1, Y1] = V.S(xy(e));
    ctx.strokeStyle = ARM[i]; ctx.lineWidth = width;
    ctx.beginPath(); ctx.moveTo(X0, Y0); ctx.lineTo(X1, Y1); ctx.stroke();
    if (labels) {
      const f = [0, 0, 0]; f[i] = len + 0.6;
      const [X, Y] = V.S(xy(f));
      ctx.fillStyle = ARM[i]; ctx.font = '600 20px "Iowan Old Style", "Palatino Linotype", Palatino, Georgia, serif';
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillText(['+', '|', '|²'][i], X, Y);
    }
  }
  ctx.restore();
}

export function dot(ctx, V, p, colour, r = 5, label = null, { ring = false, dx = 8, dy = -8 } = {}) {
  const [X, Y] = V.S(p);
  ctx.beginPath(); ctx.arc(X, Y, r, 0, 2 * Math.PI);
  if (ring) { ctx.strokeStyle = colour; ctx.lineWidth = 2; ctx.stroke(); } else { ctx.fillStyle = colour; ctx.fill(); }
  if (label) {
    ctx.fillStyle = COL.ink; ctx.font = '16px "Iowan Old Style", "Palatino Linotype", Palatino, Georgia, serif';
    ctx.textAlign = dx >= 0 ? 'left' : 'right'; ctx.textBaseline = 'middle';
    ctx.fillText(label, X + dx, Y + dy);
  }
}

export function arrow(ctx, V, p, q, colour, width = 2.2, { dash = null, head = 9 } = {}) {
  const [X0, Y0] = V.S(p); const [X1, Y1] = V.S(q);
  const L = Math.hypot(X1 - X0, Y1 - Y0);
  if (L < 1) return;
  ctx.save();
  ctx.strokeStyle = colour; ctx.fillStyle = colour; ctx.lineWidth = width;
  if (dash) ctx.setLineDash(dash);
  const ux = (X1 - X0) / L, uy = (Y1 - Y0) / L;
  const h = Math.min(head, L * 0.45);
  ctx.beginPath(); ctx.moveTo(X0, Y0); ctx.lineTo(X1 - ux * h * 0.8, Y1 - uy * h * 0.8); ctx.stroke();
  ctx.setLineDash([]);
  ctx.beginPath();
  ctx.moveTo(X1, Y1);
  ctx.lineTo(X1 - ux * h - uy * h * 0.5, Y1 - uy * h + ux * h * 0.5);
  ctx.lineTo(X1 - ux * h + uy * h * 0.5, Y1 - uy * h - ux * h * 0.5);
  ctx.closePath(); ctx.fill();
  ctx.restore();
}

// arc showing a turn from t0 to t1 (fractions of a circle, clockwise from red arm), radius in pixels
export function turnArc(ctx, V, radiusPx, t0, t1, colour, { width = 2, head = true, label = null } = {}) {
  const [X, Y] = V.S([0, 0]);
  const a0 = canvasAngle(t0), a1 = canvasAngle(t1);
  // clockwise in the drawing = increasing canvas angle
  ctx.save();
  ctx.strokeStyle = colour; ctx.fillStyle = colour; ctx.lineWidth = width;
  ctx.beginPath(); ctx.arc(X, Y, radiusPx, a0, a1, t1 < t0); ctx.stroke();
  if (head && Math.abs(t1 - t0) > 0.02) {
    const ex = X + radiusPx * Math.cos(a1), ey = Y + radiusPx * Math.sin(a1);
    const dir = t1 > t0 ? 1 : -1;
    const tx = -Math.sin(a1) * dir, ty = Math.cos(a1) * dir;
    const h = 8;
    ctx.beginPath(); ctx.moveTo(ex, ey);
    ctx.lineTo(ex - tx * h - ty * h * 0.5, ey - ty * h + tx * h * 0.5);
    ctx.lineTo(ex - tx * h + ty * h * 0.5, ey - ty * h - tx * h * 0.5);
    ctx.closePath(); ctx.fill();
  }
  if (label) {
    const am = canvasAngle((t0 + t1) / 2);
    ctx.font = '15px "Iowan Old Style", "Palatino Linotype", Palatino, Georgia, serif'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    ctx.fillText(label, X + (radiusPx + 14) * Math.cos(am), Y + (radiusPx + 14) * Math.sin(am));
  }
  ctx.restore();
}

// colour of a lattice point: mix of its recipe colours (for prime pictures)
export function mixColour(v) {
  const hex = (c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16));
  const tot = v[0] + v[1] + v[2] || 1;
  const rgb = [0, 0, 0];
  v.forEach((w, i) => { const c = hex(ARM[i]); for (let k = 0; k < 3; k++) rgb[k] += (c[k] * w) / tot; });
  return `rgb(${rgb.map((x) => Math.round(x)).join(',')})`;
}

export function onResize(fn) {
  let t;
  window.addEventListener('resize', () => { clearTimeout(t); t = setTimeout(fn, 80); });
}
