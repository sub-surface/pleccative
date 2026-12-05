// Group small positions by how they behave when added to races (integer stalks), and see which stacked
// gadgets look like integers, or like halves of one.
import * as H from '../../site/src/scripts/hb.js';
import { Solver, prepare } from '../../site/src/scripts/hb-solve.js';
const build = (L) => { const pos = { par: [], col: '', arm: [] }; for (const s of L) [...s].forEach((c, i) => { pos.par.push(i ? pos.par.length - 1 : -1); pos.col += c; pos.arm.push(0); }); return pos; };
const orders = (L, turn, until) => { const P = prepare(H.start(build(L), until)); return new Solver({ ...P, until }, { budget: 5e6 }).outcomes(P.alive, turn, 'RGB').join(' '); };
const ctx = [];
for (let a = 0; a <= 3; a++) for (let b = 0; b <= 3; b++) for (let c = 0; c <= 3; c++) ctx.push([a && 'R'.repeat(a), b && 'G'.repeat(b), c && 'B'.repeat(c)].filter(Boolean));
const sig = (L) => ctx.flatMap((T) => ['last', 'first'].flatMap((u) => [...'RGB'].map((t) => orders([...L, ...T], t, u)))).join(';');
const name = (L) => L.join('+') || '∅';
// integers ⟨a,b,c⟩ with a,b,c ≤ 3, then reduced: their signature classes
const classes = new Map();
const add = (L, tag) => { const s = sig(L); if (!classes.has(s)) classes.set(s, []); classes.get(s).push(tag ?? name(L)); };
for (let a = 0; a <= 3; a++) for (let b = 0; b <= 3; b++) for (let c = 0; c <= 3; c++) {
  if (Math.min(a, b, c) > 0) continue;   // reduced recipes only
  if (a + b + c === 0) continue;
  add([a && 'R'.repeat(a), b && 'G'.repeat(b), c && 'B'.repeat(c)].filter(Boolean), `⟨${a},${b},${c}⟩`);
}
const gadgets = ['GR', 'BR', 'RG', 'RB', 'GB', 'BG', 'GGR', 'GRR', 'GRG', 'BGR', 'GBR'];
for (const g of gadgets) { add([g]); add([g, g]); add([g, 'R']); add([g, 'G']); add([g, 'B']); }
add(['GR', 'BR']); add(['GR', 'RG']); add(['GR', 'RB']); add(['GR', 'GR', 'GR', 'GR']);
let shown = 0;
for (const [, names] of classes) {
  const ints = names.filter((n) => n.startsWith('⟨')), others = names.filter((n) => !n.startsWith('⟨'));
  if (others.length) { console.log(`${ints.length ? ints.join(' = ') : '(no integer)'}  ≈  ${others.join(', ')}`); shown++; }
}
console.log(`\n${classes.size} classes; ${shown} contain gadgets`);
