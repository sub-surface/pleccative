// The three two-player values of a position: for each pair, the third colour frozen (it cannot be cut, but it
// still falls) - Conway's value, positive for the first of the pair. For a race ⟨a,b,c⟩ they are a−b, b−c, c−a
// and add to 0. Their sum, the "curl", measures what stacking colours adds.
import * as H from '../../site/src/scripts/hb.js';
import { prepare, conway, fraction } from '../../site/src/scripts/hb-solve.js';
const build = (L) => { const pos = { par: [], col: '', arm: [] }; for (const s of L) [...s].forEach((c, i) => { pos.par.push(i ? pos.par.length - 1 : -1); pos.col += c; pos.arm.push(0); }); return pos; };
function pairs(L) {
  const P0 = prepare(H.start(build(L)));
  return [['R', 'G'], ['G', 'B'], ['B', 'R']].map(([a, b]) => conway({ ...P0, live: [a, b] }).value);
}
const rows = [['R','G','B'], ['RR','G'], ['GR'], ['RG'], ['BR'], ['GR','GR'], ['GRR'], ['GGR'], ['GBR'], ['BGR'], ['RGB'], ['GR','BR'], ['GR','RB'], ['GR','RG'], ['GBRGBR'], ['RBGRBG']];
for (const L of rows) {
  const v = pairs(L);
  const curl = v[0] + v[1] + v[2];
  console.log(`${L.join('+').padEnd(10)} RG ${fraction(v[0]).padStart(5)}  GB ${fraction(v[1]).padStart(5)}  BR ${fraction(v[2]).padStart(5)}   curl ${fraction(curl)}`);
}
