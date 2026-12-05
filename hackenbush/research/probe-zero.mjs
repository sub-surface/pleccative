import * as H from '../../site/src/scripts/hb.js';
import { Solver, prepare } from '../../site/src/scripts/hb-solve.js';
const build = (L) => { const pos = { par: [], col: '', arm: [] }; for (const s of L) [...s].forEach((c, i) => { pos.par.push(i ? pos.par.length - 1 : -1); pos.col += c; pos.arm.push(0); }); return pos; };
const orders = (L, turn, until) => { const P = prepare(H.start(build(L), until)); return new Solver({ ...P, until }, { budget: 5e6 }).outcomes(P.alive, turn, 'RGB').join(' '); };
const out = [];
for (let a = 0; a <= 3; a++) for (let b = 0; b <= 3; b++) for (let c = 0; c <= 3; c++) for (const until of ['last', 'first']) for (const t of 'RGB') {
  const T = [a && 'R'.repeat(a), b && 'G'.repeat(b), c && 'B'.repeat(c)].filter(Boolean);
  if (!T.length) continue;
  const x = orders([...T, 'R', 'G', 'B'], t, until), y = orders(T, t, until);
  if (x !== y) out.push(`⟨${a},${b},${c}⟩ ${t} first, ${until}: with RGB ${x} | without ${y}`);
}
console.log(out.length, 'differences among integer stalks'); console.log(out.slice(0, 40).join('\n'));
