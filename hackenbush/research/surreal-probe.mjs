// Do three-player Hackenbush positions have "values" beyond the pleccative integers?
// Test: P ≡ Q when, for every context T in a family and every first mover and both rule sets, P+T and Q+T have
// the same set of finishing orders under the rank-aware model (hb-solve.js). Run: node hackenbush/research/surreal-probe.mjs
import * as H from '../../site/src/scripts/hb.js';
import { Solver, prepare } from '../../site/src/scripts/hb-solve.js';

// a position is a list of stalks, each a string of colours from the ground up, e.g. 'GR' = green with red on top
function build(stalkList) {
  const pos = { par: [], col: '', arm: [] };
  for (const s of stalkList) {
    [...s].forEach((c, i) => { pos.par.push(i ? pos.par.length - 1 : -1); pos.col += c; pos.arm.push(0); });
  }
  return pos;
}
const memo = new Map();
function orders(stalkList, turn, until) {
  const key = [...stalkList].sort().join('.') + '|' + turn + until;
  if (memo.has(key)) return memo.get(key);
  let r;
  if (!stalkList.length) r = 'none';
  else {
    const st = H.start(build(stalkList), until);
    const P = prepare(st);
    r = new Solver({ ...P, until }, { budget: 5e6 }).outcomes(P.alive, turn, 'RGB').join(' ');
  }
  memo.set(key, r);
  return r;
}

const ints = [];
for (let a = 0; a <= 3; a++) for (let b = 0; b <= 3; b++) for (let c = 0; c <= 3; c++) ints.push([a, b, c]);
const intStalks = ([a, b, c]) => [a && 'R'.repeat(a), b && 'G'.repeat(b), c && 'B'.repeat(c)].filter(Boolean);
const extras = [[], ['GR'], ['RG'], ['BR'], ['RB'], ['GB'], ['BG']];
const contexts = [];
for (const i of ints) for (const x of extras) { const t = [...intStalks(i), ...x]; if (t.join('').length <= 9) contexts.push(t); }

function equivalent(p, q) {
  let bad = 0, total = 0, example = null;
  for (const until of ['last', 'first']) for (const T of contexts) for (const turn of 'RGB') {
    total++;
    const a = orders([...p, ...T], turn, until), b = orders([...q, ...T], turn, until);
    if (a !== b) { bad++; example ||= { context: T.join('+') || '∅', turn, until, left: a, right: b }; }
  }
  return { bad, total, example };
}

const CLAIMS = [
  ['R+G+B ≡ ∅ (one of each colour is nothing: the pleccative identity)', ['R', 'G', 'B'], []],
  ['RR+GG+BB ≡ ∅', ['RR', 'GG', 'BB'], []],
  ['R+G ≡ BB… no: R+G ≡ B-less? (R+G ≡ |B owed|) skip', null, null],
  ['GR ≡ BR (it does not matter who holds the red up)', ['GR'], ['BR']],
  ['GR+GR ≡ R+G (two halves of red over green = one red, one green)', ['GR', 'GR'], ['R', 'G']],
  ['GR+GR+B ≡ R (the same, cancelling green against R+G+B)', ['GR', 'GR', 'B'], ['R']],
  ['GR+BR ≡ R+? : GR+BR ≡ R+G+B-…  test GR+BR ≡ RR+G+B−R = R (after cancelling)', ['GR', 'BR'], ['R']],
  ['GR+BR+R ≡ RR (stacked reds add like halves?)', ['GR', 'BR', 'R'], ['RR']],
  ['GR ≡ R (does the support matter at all?)', ['GR'], ['R']],
  ['GR ≡ ∅', ['GR'], []],
].filter(([, p]) => p);

console.log(`${contexts.length} contexts × 3 first movers × 2 rule sets\n`);
for (const [name, p, q] of CLAIMS) {
  const r = equivalent(p, q);
  console.log(`${r.bad === 0 ? 'HOLDS ' : 'fails '} ${name}   (${r.bad}/${r.total} differ)`);
  if (r.example) console.log('        e.g.', JSON.stringify(r.example));
}
