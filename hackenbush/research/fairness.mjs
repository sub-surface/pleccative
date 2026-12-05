// How fair are generated positions, by shape and colour mixing? For each setting, solve many positions with Red
// to move first (last-one-standing rules) and count:
//   doomed   the first mover is out first however they play (every best-play order has them last)
//   seat pts average points each seat can be sure of: 1st, 2nd and 3rd to move
//   king     more than one finishing order with best play: someone indifferent chooses for the others
//   open     what fairPosition filters for: any of the three could go out first, nobody safe from a coalition
// Then whether a long one-colour run at the base of a limb changes any of that.
import * as H from '../../site/src/scripts/hb.js';
import { Solver, prepare, fairPosition } from '../../site/src/scripts/hb-solve.js';

const N = Number(process.argv[2] || 150);
function measure(pos) {
  const st = H.start(pos);
  const P = prepare(st);
  const S = new Solver(P, { budget: 3e6 });
  const orders = S.outcomes(P.alive, 'R', 'RGB');
  const sure = [...'RGB'].map((c) => Math.min(...orders.map((o) => S.pts(o, c))));
  return { orders, sure, doomed: orders.every((o) => o.at(-1) === 'R'), king: orders.length > 1 };
}
function baseRun(pos) {
  // longest run of one colour straight up from a root, in arm 0
  let best = 0;
  pos.par.forEach((p, i) => {
    if (p >= 0 || pos.arm[i] !== 0) return;
    const walk = (j, len) => { best = Math.max(best, len); pos.par.forEach((q, k) => { if (q === j && pos.col[k] === pos.col[i]) walk(k, len + 1); }); };
    walk(i, 1);
  });
  return best;
}
const rows = [];
for (const shape of ['bush', 'stalks']) for (const mix of ['calm', 'mixed', 'tangled']) for (const filter of [false, true]) {
  let doomed = 0, king = 0, open = 0;
  const seat = [0, 0, 0];
  const byRun = new Map();
  for (let k = 0; k < N; k++) {
    const seed = 1000 + k * 7919;
    const f = filter ? fairPosition(seed, 5, { shape, mix }) : { pos: H.generate(seed, 5, { shape, mix }) };
    if (filter && f.open) open++;
    const m = measure(f.pos);
    doomed += m.doomed; king += m.king;
    m.sure.forEach((x, i) => { seat[i] += x; });
    const r = Math.min(4, baseRun(f.pos));
    const b = byRun.get(r) || { n: 0, king: 0, doomed: 0 };
    b.n++; b.king += m.king; b.doomed += m.doomed; byRun.set(r, b);
  }
  rows.push({ shape, mix, filter: filter ? 'open' : 'raw', doomed: (100 * doomed / N).toFixed(0) + '%', king: (100 * king / N).toFixed(0) + '%',
    'sure 1st/2nd/3rd': seat.map((x) => (x / N).toFixed(2)).join(' / '), open: filter ? (100 * open / N).toFixed(0) + '%' : '',
    'king by base run 1/2/3/4+': [1, 2, 3, 4].map((r) => (byRun.get(r) ? `${Math.round(100 * byRun.get(r).king / byRun.get(r).n)}%(${byRun.get(r).n})` : '-')).join(' ') });
}
console.table(rows);
