// The triaxial numbers (paper/triaxial.typ, Part I), for the playground, the tables page, the API and the tests.
//
// A number is 0 or a sign and a positive magnitude: { s, m } with s = 0, 1, 2 for the rays +, |, − (red, green,
// blue) and m > 0. Zero is { s: 0, m: 0 }. Fusion adds signs mod 3 with | as one third of a turn, so − ⊗ − = |;
// the paper writes signs in Otoor's order (+ = 0, − = 1, | = 2), which is the mirror image of this one, and the
// mirror respects every operation, so the two agree on every result.
//
//   combination  a ⊕ b   the tug of war                        (Definition 3.1)
//   separation   a ⊖ b   every x with b ⊕ x = a (one or two)   (Definition 4.1)
//   fusion       a ⊗ b   add signs, multiply magnitudes        (Definition 5.1)
//   diffusion    a ⊘ b   subtract signs, divide magnitudes
//   flat sum     [a, b, …]  total each ray, largest minus middle (Definition 3.10)
//
// Pure: no DOM. The parser and evaluator at the bottom are the playground's expression language.

export const SIGN = ['+', '|', '−'];
export const RAY_NAME = ['red', 'green', 'blue'];
export const OP = { cm: '⊕', se: '⊖', fu: '⊗', fi: '⊘', pow: '^' };
const EPS = 1e-9;
export const clean = (x) => {
  const r = Math.round(x);
  return Math.abs(x - r) < 1e-9 ? r : Math.round(x * 1e12) / 1e12;
};
const mod3 = (k) => ((k % 3) + 3) % 3;

export const ZERO = Object.freeze({ s: 0, m: 0 });
export function num(s, m) {
  if (Math.abs(m) < EPS) return ZERO;
  if (!(m > 0)) throw new Error('A magnitude is a positive real number.');
  return { s: mod3(s), m: clean(m) };
}
export const isZero = (x) => x.m === 0;
export const same = (x, y) => (isZero(x) && isZero(y)) || (x.s === y.s && Math.abs(x.m - y.m) < 1e-9 * Math.max(1, x.m));
export const uniq = (xs) => xs.reduce((out, x) => (out.some((y) => same(x, y)) ? out : [...out, x]), []);
export const sortNums = (xs) => [...xs].sort((a, b) => a.s - b.s || a.m - b.m);

// ------------------------------------------------------------------------------------------------ writing numbers
export function fmtMag(m) {
  const c = clean(m);
  if (Number.isInteger(c)) return String(c);
  const sq = clean(c * c);
  if (Number.isInteger(sq) && sq < 1000 && !Number.isInteger(Math.sqrt(sq))) return `√${sq}`;
  for (const d of [2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 27]) {
    const n = c * d;
    if (Math.abs(n - Math.round(n)) < 1e-9 && Math.abs(n) < 10000) return `${Math.round(n)}/${d}`;
  }
  const a = Math.abs(c);
  return a !== 0 && (a < 1e-4 || a >= 1e9) ? c.toExponential(5).replace(/\.?0+e/, 'e') : String(Number(c.toPrecision(8)));
}
export const show = (x) => (isZero(x) ? '0' : `${SIGN[x.s]}${fmtMag(x.m)}`);
export const html = (x) => (isZero(x) ? '<span class="z0">0</span>' : `<span class="s${x.s}">${SIGN[x.s]}${fmtMag(x.m)}</span>`);
export const showSet = (xs) => (xs.length === 0 ? '∅' : xs.length === 1 ? show(xs[0]) : `{${xs.map(show).join(', ')}}`);

/** One number: '+5', '5', '|7', '-3', '−3', '0', '|2.5', '|1/3'. */
export function parseNum(t) {
  const s = String(t).trim().replace(/\s+/g, '').replace(/−/g, '-');
  const m = s.match(/^([+|-]?)(\d+(?:\.\d+)?(?:\/\d+)?|\.\d+)$/);
  if (!m) throw new Error(`“${t}” is not a triaxial number. Write +5, |7 or −3: one sign, then a magnitude.`);
  const [p, q] = m[2].split('/');
  const v = parseFloat(p) / (q ? parseInt(q, 10) : 1);
  if (!Number.isFinite(v)) throw new Error(`“${t}” has no finite magnitude.`);
  return num(m[1] === '|' ? 1 : m[1] === '-' ? 2 : 0, v);
}

// ------------------------------------------------------------------------------------------------ the operations
/** Combination: same ray, magnitudes add; different rays, the larger wins by the difference. */
export function cm(a, b) {
  if (isZero(a)) return { z: b, why: '0 is the identity.' };
  if (isZero(b)) return { z: a, why: '0 is the identity.' };
  if (a.s === b.s) return { z: num(a.s, a.m + b.m), why: `same ray: the magnitudes add, ${fmtMag(a.m)} + ${fmtMag(b.m)}` };
  if (Math.abs(a.m - b.m) < EPS) return { z: ZERO, why: 'different rays, equal magnitudes: they cancel' };
  const [w, l] = a.m > b.m ? [a, b] : [b, a];
  return { z: num(w.s, w.m - l.m), why: `different rays: ${fmtMag(w.m)} beats ${fmtMag(l.m)} by ${fmtMag(w.m - l.m)} on the ${SIGN[w.s]} ray` };
}
export const add = (a, b) => cm(a, b).z;

/** Separation a ⊖ b: every x with b ⊕ x = a. Always one or two answers (Theorem 4.2). */
export function se(a, b) {
  if (isZero(b)) return [a];
  if (isZero(a)) return [num(b.s + 1, b.m), num(b.s + 2, b.m)];
  if (a.s !== b.s) return [num(a.s, a.m + b.m)];
  if (Math.abs(a.m - b.m) < EPS) return [ZERO];
  if (a.m > b.m) return [num(a.s, a.m - b.m)];
  return [num(a.s + 1, b.m - a.m), num(a.s + 2, b.m - a.m)];
}
export const opp = (a) => se(ZERO, a);
export const fu = (a, b) => (isZero(a) || isZero(b) ? ZERO : num(a.s + b.s, a.m * b.m));
export function inv(a) { if (isZero(a)) throw new Error('0 has no inverse for fusion.'); return num(-a.s, 1 / a.m); }
export const fi = (a, b) => fu(a, inv(b));
export const mirror = (a) => (isZero(a) ? a : num(-a.s, a.m));
export const dist = (a, b) => (isZero(a) ? b.m : isZero(b) ? a.m : a.s === b.s ? Math.abs(a.m - b.m) : a.m + b.m);

/** Integer power: the sign times n, the magnitude to the n. */
export function pow(a, n) {
  if (!Number.isInteger(n)) throw new Error('Powers take a whole-number exponent here; for others use an exponent pair a^(k, x).');
  if (isZero(a)) { if (n <= 0) throw new Error('0 has no power with exponent ≤ 0.'); return ZERO; }
  return num(a.s * n, a.m ** n);
}
/** Exponent pair (k, x) ∈ ℤ₃ × ℝ (Definition 6.4): a^(k, x) = (k·sign, m^x). */
export function epow(a, k, x) {
  if (isZero(a)) { if (x <= 0) throw new Error('0 has no such power.'); return ZERO; }
  return num(a.s * mod3(k), a.m ** x);
}
/** Every x with x^n = a. For 3 ∤ n exactly one; for 3 | n three (a on +) or none. */
export function roots(a, n) {
  if (!Number.isInteger(n) || n < 1) throw new Error('Roots are for whole n ≥ 1.');
  if (isZero(a)) return [ZERO];
  const m = a.m ** (1 / n);
  if (n % 3 !== 0) { const ninv = mod3(n) === 1 ? 1 : 2; return [num(a.s * ninv, m)]; }
  return a.s === 0 ? [num(0, m), num(1, m), num(2, m)] : [];
}
/** Logarithm (Definition 6.3): the pair (sign, ln m) in ℤ₃ × ℝ. */
export function log(a) { if (isZero(a)) throw new Error('0 has no logarithm.'); return { k: a.s, x: Math.log(a.m) }; }

/** Flat sum: total each ray, then the largest total minus the middle one, on the largest's ray. */
export function flat(xs) {
  const totals = [0, 0, 0];
  for (const x of xs) totals[x.s] += x.m;
  const order = [0, 1, 2].sort((i, j) => totals[j] - totals[i]);
  const [hi, mid, lo] = order;
  return { totals: totals.map(clean), hi, mid, lo, z: num(hi, totals[hi] - totals[mid]) };
}

/** Every way to bracket a1 ⊕ … ⊕ an (Catalan many), as { text, z }. Capped at n = 9 (1430 bracketings). */
export function bracketings(xs) {
  if (xs.length > 9) throw new Error('At most 9 terms (1430 bracketings).');
  const memo = new Map();
  const go = (i, j) => {
    const key = `${i},${j}`;
    if (memo.has(key)) return memo.get(key);
    let out;
    if (i === j) out = [{ text: show(xs[i]), z: xs[i] }];
    else {
      out = [];
      for (let k = i; k < j; k++) for (const L of go(i, k)) for (const R of go(k + 1, j)) {
        const lt = k > i ? `(${L.text})` : L.text, rt = k + 1 < j ? `(${R.text})` : R.text;
        out.push({ text: `${lt} ⊕ ${rt}`, z: add(L.z, R.z) });
      }
    }
    memo.set(key, out);
    return out;
  };
  return go(0, xs.length - 1);
}
/** The bracketings grouped by value, most common first. */
export function bracketValues(xs) {
  const all = bracketings(xs);
  const groups = [];
  for (const b of all) {
    const g = groups.find((h) => same(h.z, b.z));
    if (g) g.items.push(b.text); else groups.push({ z: b.z, items: [b.text] });
  }
  return { count: all.length, groups: groups.sort((a, b) => b.items.length - a.items.length) };
}

/** The flat exponential E(z) = [+1, z, z²/2!, …] (Section 10): the ray totals, and their flat sum. */
export function flatExp(z) {
  const totals = [0, 0, 0];
  let t = 1;
  for (let n = 0; n < 400; n++) {
    if (n > 0) t *= z.m / n;
    if (!Number.isFinite(t)) throw new Error('Too large to sum.');
    totals[mod3(z.s * n)] += t;
    if (n > z.m + 20 && t < 1e-18 * Math.max(...totals)) break;
  }
  const f = flat(totals.map((m, s) => num(s, m)));
  return { totals: totals.map(clean), z: f.z };
}

/** The value of a sign table cell. */
export const signOf = { fu: (a, b) => mod3(a + b), fi: (a, b) => mod3(a - b), cm: (a, b) => (a === b ? a : null) };

// ------------------------------------------------------------------------------------------------ expressions
// Grammar (lowest first):  expr := term ((⊕ | ⊖ | binary + | binary −) term)*
//                          term := unary ((⊗ | ⊘ | × | * | ÷ | /) unary)*
//                          unary := literal | power ;  power := atom (^ exponent)?
// A sign belongs to its number: |2^3 = (|2)^3. After an operand, + and − are combination and separation.
const FUNCS = {
  sqrt: 1, cbrt: 1, root: 2, inv: 1, opp: 1, mirror: 1, log: 1, mag: 1, abs: 1, exp: 1, dist: 2, flat: -1, brackets: -1,
};
const ALIASES = { size: 'mag', magnitude: 'mag', all: 'brackets', ln: 'log' };
const CONSTS = { e: Math.E, pi: Math.PI, 'π': Math.PI, phi: (1 + Math.sqrt(5)) / 2, 'φ': (1 + Math.sqrt(5)) / 2 };
export const FUNC_NAMES = Object.keys(FUNCS);

function tokenize(src) {
  const s = src.replace(/−/g, '-').replace(/[⊗×·*]/g, '*').replace(/[⊘÷]/g, '/').replace(/[⊕◎]/g, '@').replace(/⊖/g, '~')
    .replace(/[⟨<]/g, '(').replace(/[⟩>]/g, ')');
  const out = [];
  let i = 0;
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; continue; }
    const start = i;
    if (c === '√' || c === '∛') { out.push({ t: 'id', v: c === '√' ? 'sqrt' : 'cbrt', s: start, e: i + 1 }); i++; continue; }
    if (c === '²' || c === '³') { out.push({ t: '^', s: start, e: i }); out.push({ t: 'num', v: c === '²' ? 2 : 3, s: start, e: i + 1 }); i++; continue; }
    if (/[\d.]/.test(c)) {
      const m = s.slice(i).match(/^(\d+\.?\d*(?:e-?\d+)?|\.\d+)(\/\d+)?/);
      const v = parseFloat(m[1]) / (m[2] ? parseInt(m[2].slice(1), 10) : 1);
      out.push({ t: 'num', v, s: start, e: i + m[0].length }); i += m[0].length; continue;
    }
    if (/[a-zπφ]/i.test(c)) {
      const m = s.slice(i).match(/^([a-z]+|π|φ)/i);
      const w = m[0].toLowerCase();
      out.push(w in CONSTS ? { t: 'num', v: CONSTS[w], s: start, e: i + m[0].length } : { t: 'id', v: w, s: start, e: i + m[0].length });
      i += m[0].length; continue;
    }
    if ('+-|*/^@~(),[]'.includes(c)) { out.push({ t: c, s: start, e: i + 1 }); i++; continue; }
    throw new Error(`I don’t know the symbol “${c}”.`);
  }
  return out;
}

export function parse(src) {
  const toks = tokenize(src);
  let p = 0;
  const peek = (o = 0) => toks[p + o];
  const take = (t) => {
    const k = toks[p];
    if (!k) throw new Error(t ? `Expected “${t}” at the end.` : 'The expression stops too early.');
    if (t && k.t !== t) throw new Error(`Expected “${t}” but found “${k.t === 'num' ? k.v : k.v ?? k.t}”.`);
    p++; return k;
  };
  const OPS = { '@': 'cm', '+': 'cm', '~': 'se', '-': 'se', '*': 'fu', '/': 'fi' };
  function expr() {
    let l = term();
    while (peek() && ['@', '+', '~', '-'].includes(peek().t)) { const op = OPS[take().t]; const r = term(); l = { k: 'bin', op, l, r, s: l.s, e: r.e }; }
    return l;
  }
  function term() {
    let l = unary();
    while (peek() && ['*', '/'].includes(peek().t)) { const op = OPS[take().t]; const r = unary(); l = { k: 'bin', op, l, r, s: l.s, e: r.e }; }
    return l;
  }
  function unary() {
    const k = peek();
    if (k && ['+', '-', '|'].includes(k.t)) {
      const n = peek(1);
      if (n && n.t === 'num') {
        p += 2;
        const lit = { k: 'lit', x: num(k.t === '|' ? 1 : k.t === '-' ? 2 : 0, n.v), s: k.s, e: n.e };
        return maybePow(lit);
      }
      if (n && ['+', '-', '|'].includes(n.t)) throw new Error(`One sign each: “${k.t === '-' ? '−' : k.t}${n.t === '-' ? '−' : n.t}…” is not a number. To turn a number, fuse it: −1 ⊗ |5.`);
      throw new Error(`A sign belongs to a magnitude. To turn a bracket, fuse it with a unit: ${k.t === '-' ? '−' : k.t}1 ⊗ (…).`);
    }
    return maybePow(atom());
  }
  function maybePow(b) {
    if (!(peek() && peek().t === '^')) return b;
    take('^');
    // an exponent pair (k, x), or a plain exponent
    if (peek() && peek().t === '(' && toks.slice(p).findIndex((t) => t.t === ',') > 0) {
      const save = p;
      try {
        take('(');
        const k = expr(); take(',');
        const x = expr(); const c = take(')');
        return { k: 'epow', a: b, kk: k, xx: x, s: b.s, e: c.e };
      } catch { p = save; }
    }
    const ex = unary();
    return { k: 'bin', op: 'pow', l: b, r: ex, s: b.s, e: ex.e };
  }
  function args() {
    const out = [expr()];
    while (peek() && peek().t === ',') { take(','); out.push(expr()); }
    return out;
  }
  function atom() {
    const k = take();
    if (k.t === 'num') return { k: 'lit', x: num(0, k.v), s: k.s, e: k.e, bare: true };
    if (k.t === '(') { const x = expr(); const c = take(')'); return { ...x, paren: true, ps: k.s, pe: c.e }; }
    if (k.t === '[') { const a = args(); const c = take(']'); return { k: 'fn', f: 'flat', args: a, s: k.s, e: c.e }; }
    if (k.t === 'id') {
      const f = ALIASES[k.v] ?? k.v;
      if (!(f in FUNCS)) throw new Error(`Unknown word “${k.v}”. Try ${FUNC_NAMES.join(', ')}, or [a, b, c] for a flat sum.`);
      if (peek() && peek().t === '(') { take('('); const a = args(); const c = take(')'); return { k: 'fn', f, args: a, s: k.s, e: c.e }; }
      const a = unary();
      return { k: 'fn', f, args: [a], s: k.s, e: a.e };
    }
    throw new Error(k.t === ')' ? 'Unmatched “)”.' : `Unexpected “${k.t}”.`);
  }
  if (!toks.length) return null;
  const tree = expr();
  if (p < toks.length) throw new Error(`Unexpected “${toks[p].t === 'num' ? toks[p].v : toks[p].v ?? toks[p].t}”.`);
  return tree;
}

const LIMIT = 81;
/**
 * Evaluate an expression. Separation and roots can give several answers; every later step is applied to each.
 * Returns { tree, values, steps, notes, extra } or null for an empty input. Real-valued results (logs,
 * magnitudes, distances) come back in extra.reals.
 */
export function evaluate(src) {
  const tree = parse(src);
  if (!tree) return null;
  const steps = [];
  const notes = new Set();
  const extra = {};
  const step = (node, kind, html_, why, draw) => steps.push({ kind, html: html_, why, draw, s: node.s, e: node.e });
  // An exponent is an ordinary real number: −1 there means minus one, not the blue ray.
  const realOf = (n) => {
    if (n.k === 'lit' && n.x.s === 2) return -n.x.m;
    const vs = ev(n);
    if (vs.length !== 1 || vs[0].s !== 0) throw new Error('An exponent must be a single number on the + ray.');
    return vs[0].m;
  };
  const cap = (xs) => { if (xs.length > LIMIT) throw new Error('Too many possibilities to show.'); return uniq(xs); };

  function ev(n) {
    if (n.k === 'lit') return [n.x];
    if (n.k === 'epow') {
      const k = realOf(n.kk), x = realOf(n.xx);
      if (!Number.isInteger(k)) throw new Error('In an exponent pair (k, x), k is a sign: 0, 1 or 2.');
      return cap(ev(n.a).map((a) => {
        const z = epow(a, k, x);
        step(n, 'pow', `${html(a)}<sup>(${mod3(k)}, ${fmtMag(x)})</sup> = ${html(z)}`, `the sign times ${mod3(k)}, the magnitude to the ${fmtMag(x)}`, { kind: 'pow', x: a, z });
        return z;
      }));
    }
    if (n.k === 'bin') {
      const ls = ev(n.l);
      if (n.op === 'pow') {
        const e = realOf(n.r);
        return cap(ls.map((a) => {
          let z;
          if (Number.isInteger(e)) z = pow(a, e);
          else if (Math.abs(e - 0.5) < EPS) { z = roots(a, 2)[0]; notes.add('a^½ is read as the square root, which is unique (2 is invertible mod 3).'); }
          else throw new Error('Use whole-number powers, √ and ∛, root(a, n), or an exponent pair a^(k, x).');
          step(n, 'pow', `${html(a)}<sup>${fmtMag(e)}</sup> = ${html(z)}`, `the sign times ${fmtMag(e)}, the magnitude to the ${fmtMag(e)}`, { kind: 'pow', x: a, z });
          return z;
        }));
      }
      const rs = ev(n.r);
      const out = [];
      for (const a of ls) for (const b of rs) {
        let zs, why;
        if (n.op === 'cm') { const r = cm(a, b); zs = [r.z]; why = r.why; }
        else if (n.op === 'se') {
          zs = se(a, b);
          why = zs.length === 2 ? `two answers: both ${fmtMag(zs[0].m)}s on the other rays satisfy ${show(b)} ⊕ x = ${show(a)}` : `the one x with ${show(b)} ⊕ x = ${show(a)}`;
          if (zs.length === 2) notes.add('Separation can have two answers (Theorem 4.2). Every later step is done for each.');
        } else if (n.op === 'fu') { zs = [fu(a, b)]; why = 'signs add, magnitudes multiply'; }
        else { zs = [fi(a, b)]; why = 'signs subtract, magnitudes divide'; }
        const shown = zs.length === 1 ? html(zs[0]) : `{${zs.map(html).join(', ')}}`;
        step(n, n.op, `${html(a)} ${OP[n.op]} ${html(b)} = ${shown}`, why, { kind: n.op, x: a, y: b, zs });
        out.push(...zs);
      }
      return cap(out);
    }
    if (n.k === 'fn') {
      const f = n.f;
      const A = n.args.map(ev);
      const arity = FUNCS[f];
      if (arity > 0 && A.length !== arity) throw new Error(`${f} takes ${arity} argument${arity > 1 ? 's' : ''}.`);
      if (f === 'flat' || f === 'brackets') {
        const combos = A.reduce((acc, a) => acc.flatMap((c) => a.map((x) => [...c, x])), [[]]);
        if (combos.length > LIMIT) throw new Error('Too many possibilities to show.');
        if (f === 'brackets') {
          if (combos.length > 1) throw new Error('brackets(…) needs single numbers.');
          const xs = combos[0];
          if (xs.length < 2) throw new Error('brackets(…) needs at least two numbers.');
          const bv = bracketValues(xs);
          const fl = flat(xs);
          extra.brackets = { xs, ...bv, flat: fl.z };
          step(n, 'brackets', `${bv.count} bracketing${bv.count > 1 ? 's' : ''}, ${bv.groups.length} value${bv.groups.length > 1 ? 's' : ''}: ${bv.groups.map((g) => html(g.z)).join(', ')}`,
            bv.groups.length === 1 ? 'every bracketing agrees' : 'brackets matter here', { kind: 'brackets', xs, groups: bv.groups, flat: fl.z });
          return uniq(bv.groups.map((g) => g.z));
        }
        return cap(combos.map((xs) => {
          const r = flat(xs);
          step(n, 'flat', `[${xs.map(html).join(', ')}] = ${html(r.z)}`,
            `ray totals +${fmtMag(r.totals[0])}, |${fmtMag(r.totals[1])}, −${fmtMag(r.totals[2])}: the largest minus the middle`, { kind: 'flat', xs, totals: r.totals, z: r.z });
          return r.z;
        }));
      }
      if (f === 'root') {
        const k = realOf(n.args[1]);
        return cap(A[0].flatMap((a) => {
          const zs = roots(a, k);
          step(n, 'root', `root(${html(a)}, ${k}) = ${zs.length ? zs.map(html).join(', ') : '<i>none</i>'}`, rootWhy(a, k, zs), { kind: 'root', x: a, zs });
          return zs;
        }));
      }
      if (f === 'dist') {
        const out = [];
        for (const a of A[0]) for (const b of A[1]) {
          const d = dist(a, b);
          (extra.reals ??= []).push({ label: `d(${show(a)}, ${show(b)})`, v: d });
          step(n, 'dist', `d(${html(a)}, ${html(b)}) = ${fmtMag(d)}`, a.s === b.s || isZero(a) || isZero(b) ? 'along one ray' : 'through 0: the magnitudes add', { kind: 'dist', x: a, y: b });
          out.push(num(0, d));
        }
        return cap(out);
      }
      return cap(A[0].flatMap((a) => {
        let zs, why = '';
        if (f === 'sqrt' || f === 'cbrt') {
          const k = f === 'sqrt' ? 2 : 3;
          zs = roots(a, k); why = rootWhy(a, k, zs);
        } else if (f === 'inv') { zs = [inv(a)]; why = 'the one inverse for fusion: turn back, magnitude 1/m'; }
        else if (f === 'opp') { zs = opp(a); why = isZero(a) ? '0 is its own opposite' : 'two opposites: the same magnitude on the other two rays'; }
        else if (f === 'mirror') { zs = [mirror(a)]; why = 'swap | and −'; }
        else if (f === 'mag' || f === 'abs') { zs = [num(0, a.m)]; why = 'the magnitude, on the + ray'; }
        else if (f === 'log') {
          const L = log(a);
          (extra.reals ??= []).push({ label: `log ${show(a)}`, v: L.x, pair: L });
          step(n, 'log', `log ${html(a)} = (${L.k}, ${fmtMag(L.x)})`, 'a pair in ℤ₃ × ℝ: the sign and the natural log of the magnitude', { kind: 'log', x: a });
          notes.add('A logarithm is a pair (sign, ln m), not a number on the tripod (Definition 6.3).');
          return [];
        } else if (f === 'exp') {
          const E = flatExp(a);
          zs = [E.z]; why = `the flat series: ray totals +${fmtMag(E.totals[0])}, |${fmtMag(E.totals[1])}, −${fmtMag(E.totals[2])}`;
          step(n, 'exp', `E(${html(a)}) = ${html(E.z)}`, why, { kind: 'flat', xs: E.totals.map((m, s) => num(s, m)), totals: E.totals, z: E.z });
          notes.add('E is the flat exponential of Section 10; it does not turn ⊕ into ⊗ (Theorem 7.1).');
          return zs;
        }
        step(n, f, `${f === 'sqrt' ? '√' : f === 'cbrt' ? '∛' : f}(${html(a)}) = ${zs.length ? zs.map(html).join(', ') : '<i>none</i>'}`, why, { kind: f, x: a, zs });
        return zs;
      }));
    }
    throw new Error('Cannot evaluate that.');
  }
  const values = ev(tree);
  return { tree, values, steps, notes: [...notes], extra };
}

function rootWhy(a, k, zs) {
  if (isZero(a)) return '0 is its only root';
  if (k % 3 !== 0) return `exactly one: ${k} is invertible mod 3, so the sign is divided by ${k}`;
  return zs.length ? `three: ${k} is a multiple of 3 and ${show(a)} is on the + ray` : `none: every ${k}th power lies on the + ray`;
}

/** The literal leaves of an expression, left to right, with their source positions (for dragging). */
export function literals(tree) {
  const out = [];
  const walk = (n) => {
    if (!n) return;
    if (n.k === 'lit') { out.push(n); return; }
    if (n.k === 'bin') { walk(n.l); if (n.op !== 'pow') walk(n.r); }
    if (n.k === 'epow') walk(n.a);
    if (n.k === 'fn') (n.f === 'root' ? n.args.slice(0, 1) : n.args).forEach(walk);
  };
  walk(tree);
  return out;
}
