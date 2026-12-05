// Drawing three-player Hackenbush in SVG: one renderer for the game board, the setup preview, the little rule
// windows and the position editor, so they all look the same and none of them redraws the tree its own way.
import * as H from './hb.js';
import { COL as PCOL } from './plec.js';

export const COL = { R: PCOL.r, G: PCOL.g, B: PCOL.b, N: '#8E8E96' };
export const INK = '#111113';
const NS = 'http://www.w3.org/2000/svg';
export const svgEl = (tag, attrs = {}) => {
  const n = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, v);
  return n;
};

/**
 * Build a tree in an <svg>. Returns a board: render(st, opts) shows a game state; layers `marks` and `overlay`
 * are free for callers (engine marks, other people's pointers). Edges are thin, square-ended lines with small
 * square joints, like the replay film.
 *   width     stroke width in tree units (an edge is 1 unit long)
 *   hit       add wide invisible hit lines for clicking, with callbacks onEdge / onHover
 */
export function drawTree(svg, pos, { width = 0.075, pad = 0.55, hit = false, onEdge = null, onHover = null, hub = 0.17, minSpan = 0 } = {}) {
  svg.replaceChildren();
  const tips = H.layout(pos).map(([x, y]) => [x, -y]);
  const xs = [0, ...tips.map((t) => t[0])], ys = [0, ...tips.map((t) => t[1])];
  let minX = Math.min(...xs) - pad, maxX = Math.max(...xs) + pad, minY = Math.min(...ys) - pad, maxY = Math.max(...ys) + pad;
  // keep small trees from being blown up to fill the box
  const span = Math.max(maxX - minX, maxY - minY);
  if (span < minSpan) {
    const cx = (minX + maxX) / 2, cy = (minY + maxY) / 2;
    minX = cx - minSpan / 2; maxX = cx + minSpan / 2; minY = cy - minSpan / 2; maxY = cy + minSpan / 2;
  }
  svg.setAttribute('viewBox', `${minX} ${minY} ${maxX - minX} ${maxY - minY}`);
  const edges = svgEl('g', { class: 'hb-edges' }), marks = svgEl('g', { class: 'hb-marks' }), overlay = svgEl('g', { class: 'hb-overlay' });
  const j = width * 0.8;   // half the joint square
  const els = pos.par.map((p, i) => {
    const [x1, y1] = p < 0 ? [0, 0] : tips[p];
    const [x2, y2] = tips[i];
    const g = svgEl('g', { class: 'hb-edge', 'data-c': pos.col[i] });
    const vis = svgEl('line', { x1, y1, x2, y2, stroke: COL[pos.col[i]], 'stroke-width': width, 'stroke-linecap': 'butt' });
    const node = svgEl('rect', { x: x2 - j, y: y2 - j, width: 2 * j, height: 2 * j, fill: INK });
    g.append(vis, node);
    const e = { g, vis, node, mid: [(x1 + x2) / 2, (y1 + y2) / 2], tip: [x2, y2], base: [x1, y1] };
    if (hit) {
      const h = svgEl('line', { x1, y1, x2, y2, stroke: 'transparent', 'stroke-width': Math.max(0.42, width * 5), class: 'hb-hit' });
      h.addEventListener('pointerenter', () => onHover?.(i));
      h.addEventListener('pointerleave', () => onHover?.(null));
      h.addEventListener('click', (ev) => onEdge?.(i, ev));
      g.append(h);
      e.hit = h;
    }
    edges.append(g);
    return e;
  });
  const hubEl = svgEl('rect', { x: -hub / 2, y: -hub / 2, width: hub, height: hub, fill: INK, class: 'hb-hub' });
  const fx = svgEl('g', { class: 'hb-fx' });
  svg.append(edges, fx, hubEl, marks, overlay);
  const still = () => matchMedia('(prefers-reduced-motion: reduce)').matches;
  const board = {
    pos, tips, els, marks, overlay, hub: hubEl, sub: H.subtrees(pos), width,
    /**
     * Show a state. fell: edges that just fell (drawn falling, then hidden); preview: edges that would fall
     * (dimmed); cuttable(i): whether the edge reacts to the pointer.
     */
    render(st, { fell = null, preview = null, cuttable = null, animate = true } = {}) {
      const slicing = animate && fell && fell.size && !still();
      if (slicing) slice(st, fell);
      els.forEach((e, i) => {
        const alive = st.alive[i];
        const frozen = alive && st.out.includes(pos.col[i]);
        const falling = !alive && fell && fell.has(i);
        // hidden once gone, except a just-fallen edge shown as a ghost; edges mid-fall are left to their animation
        if (!e.anim) e.g.classList.toggle('dead', !alive && !(falling && !slicing));
        e.g.classList.toggle('ghost', !!falling && !slicing);
        e.g.classList.toggle('frozen', frozen);
        e.g.classList.toggle('dim', !!(preview && alive && preview.has(i)));
        if (e.hit) e.hit.style.cursor = cuttable && alive && cuttable(i) ? 'pointer' : 'default';
      });
    },
  };
  /**
   * The cut itself: a tick flashes across the edge, the edge splits at its middle, the stump shrinks back to
   * its joint, and the top half tips over and falls with everything it held up.
   */
  function slice(st, fell) {
    const cutE = [...fell].find((i) => pos.par[i] < 0 || !fell.has(pos.par[i]));
    if (cutE === undefined) return;
    const E = els[cutE];
    const [bx, by] = E.base, [tx, ty] = E.tip;
    const mx = (bx + tx) / 2, my = (by + ty) / 2;
    const len = Math.hypot(tx - bx, ty - by) || 1;
    const ux = (tx - bx) / len, uy = (ty - by) / len;
    const gap = width * 0.6;
    const colour = COL[pos.col[cutE]];
    // the stump: from the joint to the cut, shrinking away
    const stump = svgEl('line', { x1: bx, y1: by, x2: mx - ux * gap, y2: my - uy * gap, stroke: colour, 'stroke-width': width });
    // the top half joins the falling group
    const top = svgEl('g');
    top.append(svgEl('line', { x1: mx + ux * gap, y1: my + uy * gap, x2: tx, y2: ty, stroke: colour, 'stroke-width': width }));
    top.append(svgEl('rect', { x: tx - width * 0.8, y: ty - width * 0.8, width: width * 1.6, height: width * 1.6, fill: INK }));
    // the blade: a short stroke across the edge
    const k = width * 4.2;
    const blade = svgEl('line', { x1: mx - uy * k, y1: my + ux * k, x2: mx + uy * k, y2: my - ux * k, stroke: INK, 'stroke-width': width * 0.45, 'stroke-linecap': 'round' });
    fx.append(stump, top, blade);
    E.g.classList.add('dead');
    const fallers = [top, ...[...fell].filter((i) => i !== cutE).map((i) => els[i].g)];
    // tip over outwards from the cut, and drop (y is down on screen)
    const side = Math.sign(tx - mx) || 1;
    const rot = side * (18 + Math.random() * 14);
    const fall = [
      { transform: 'translate(0px, 0px) rotate(0deg)', opacity: 1 },
      { transform: `translate(${side * 0.08}px, 0.05px) rotate(${rot * 0.25}deg)`, opacity: 1, offset: 0.25 },
      { transform: `translate(${side * 0.35}px, 1.6px) rotate(${rot}deg)`, opacity: 0 },
    ];
    for (const g of fallers) {
      g.classList.remove('dead');
      g.style.transformOrigin = `${mx}px ${my}px`;
      const a = g.animate(fall, { duration: 950, easing: 'cubic-bezier(.45,0,.85,.55)', fill: 'forwards' });
      const idx = els.findIndex((x) => x.g === g);
      if (idx >= 0) els[idx].anim = a;
      a.onfinish = () => {
        if (idx >= 0) { els[idx].anim = null; a.cancel(); g.classList.add('dead'); }
        else g.remove();
      };
    }
    stump.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 650, easing: 'ease-out', fill: 'forwards' }).onfinish = () => stump.remove();
    blade.animate([{ opacity: 0, transform: 'scale(0.4)' }, { opacity: 1, transform: 'scale(1)', offset: 0.35 }, { opacity: 0, transform: 'scale(1.15)' }],
      { duration: 380, easing: 'ease-out', fill: 'forwards' }).onfinish = () => blade.remove();
    blade.style.transformOrigin = `${mx}px ${my}px`;
  }

  return board;
}

/** The edges that fell on the last action of a line. */
export function lastFell(pos, actions, until, analysis = true) {
  if (!actions.length) return new Set();
  try {
    const a = H.replay(pos, actions.slice(0, -1), analysis, until);
    const b = H.replay(pos, actions, analysis, until);
    return new Set(a.alive.map((x, i) => (x && !b.alive[i] ? i : -1)).filter((i) => i >= 0));
  } catch { return new Set(); }
}

/**
 * A little window that plays a game on a loop. `script()` returns { pos, actions, until, captions? } where
 * captions[k] is the text shown after k actions: our own HTML, never user input (missing entries keep the
 * previous text). Pauses when off
 * screen; with reduced motion it shows the position and waits for a click.
 */
export class Preview {
  constructor(svg, script, { interval = 700, hold = 2200, caption = null, width = 0.085, minSpan = 0 } = {}) {
    Object.assign(this, { svg, script, interval, hold, caption, width, minSpan });
    this.timer = null; this.visible = true; this.gen = 0;
    this.still = matchMedia('(prefers-reduced-motion: reduce)').matches;
    if ('IntersectionObserver' in window) {
      new IntersectionObserver(([en]) => { this.visible = en.isIntersecting; if (this.visible && !this.timer && !this.still) this.step(); }).observe(svg);
    }
    svg.addEventListener('click', () => this.restart());
    this.restart();
  }

  restart(newScript) {
    if (newScript) this.script = newScript;
    clearTimeout(this.timer); this.timer = null;
    const gen = ++this.gen;
    Promise.resolve(this.script()).then((s) => {
      if (gen !== this.gen || !s) return;
      this.s = s;
      this.board = drawTree(this.svg, s.pos, { width: this.width, minSpan: this.minSpan });
      this.st = H.start(s.pos, s.until);
      this.k = 0;
      this.board.render(this.st);
      this.say(0);
      if (!this.still) this.timer = setTimeout(() => this.step(), this.hold * 0.6);
    });
  }

  say(k) {
    if (!this.caption || !this.s.captions) return;
    for (let i = k; i >= 0; i--) if (this.s.captions[i] !== undefined) { this.caption.innerHTML = this.s.captions[i]; return; }
  }

  step() {
    this.timer = null;
    if (!this.s) return;
    if (!this.visible) return;              // resumes from the observer
    if (this.k >= this.s.actions.length || this.st.over) {
      this.timer = setTimeout(() => this.restart(), this.hold);
      return;
    }
    const a = this.s.actions[this.k++];
    const before = this.st.alive.slice();
    if (H.apply(this.st, a, true) === null) { this.timer = setTimeout(() => this.restart(), this.hold); return; }
    const fell = new Set(before.map((x, i) => (x && !this.st.alive[i] ? i : -1)).filter((i) => i >= 0));
    this.board.render(this.st, { fell });
    this.say(this.k);
    const slow = this.s.pauses?.[this.k] || 0;
    this.timer = setTimeout(() => this.step(), this.interval + slow);
  }
}
