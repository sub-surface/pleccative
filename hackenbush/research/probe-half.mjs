// Conway: a green edge with a red edge on top is half a green edge (green holds it up). With blue out of the game
// this is ordinary two-player Hackenbush, so GR+GR ≡ G must hold there. Where does it break with blue playing?
import * as H from '../../site/src/scripts/hb.js';
import { Solver, prepare } from '../../site/src/scripts/hb-solve.js';
const build = (L) => { const pos = { par: [], col: '', arm: [] }; for (const s of L) [...s].forEach((c, i) => { pos.par.push(i ? pos.par.length - 1 : -1); pos.col += c; pos.arm.push(0); }); return pos; };
const res = (L, turn, until) => { const P = prepare(H.start(build(L), until)); const S = new Solver({ ...P, until }, { budget: 5e6 }); return S.outcomes(P.alive, turn, 'RGB').join(' '); };
for (const [p, q, label] of [[['GR', 'GR'], ['G'], 'GR+GR ≡ G'], [['GR', 'GR', 'R'], ['G', 'R'], 'GR+GR+R ≡ G+R'], [['GRR'], ['GR', 'R'], 'GRR ≡ ?'], [['GR', 'GR', 'GR', 'GR'], ['G', 'G'], '4·GR ≡ GG']]) {
  let bad = 0, n = 0, blueOut = [0, 0], ex = null;
  for (let a = 0; a <= 4; a++) for (let b = 0; b <= 4; b++) for (let c = 0; c <= 4; c++) for (const t of 'RGB') for (const u of ['last', 'first']) {
    const T = [a && 'R'.repeat(a), b && 'G'.repeat(b), c && 'B'.repeat(c)].filter(Boolean);
    const x = res([...p, ...T], t, u), y = res([...q, ...T], t, u);
    n++;
    if (c === 0) blueOut[1]++;
    if (x !== y) { bad++; if (c === 0) blueOut[0]++; ex ||= `⟨${a},${b},${c}⟩ ${t} first ${u}: ${x} vs ${y}`; }
  }
  console.log(`${label}: ${bad}/${n} contexts differ; with no blue edges ${blueOut[0]}/${blueOut[1]}${ex ? `\n   e.g. ${ex}` : ''}`);
}
