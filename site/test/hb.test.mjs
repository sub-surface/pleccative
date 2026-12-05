// node --test site/test   (no dependencies)
import test from 'node:test';
import assert from 'node:assert/strict';
import * as H from '../src/scripts/hb.js';
import * as S from '../src/scripts/hb-solve.js';

// The film's tree (hackenbush3/verify_h3.py MAIN): red limb 5, green 6, blue 4, all separated.
const FILM = (() => {
  const spec = [
    ['rA', null, 'R'], ['rB', 'rA', 'R'], ['rC', 'rA', 'R'], ['rD', 'rB', 'R'], ['rE', 'rB', 'R'],
    ['gA', null, 'G'], ['gB', 'gA', 'G'], ['gF', 'gB', 'G'], ['gC', 'gA', 'G'], ['gD', 'gC', 'G'], ['gE', 'gC', 'G'],
    ['bA', null, 'B'], ['bB', 'bA', 'B'], ['bC', 'bA', 'B'], ['bD', 'bC', 'B'],
  ];
  const idx = Object.fromEntries(spec.map(([n], i) => [n, i]));
  return {
    idx,
    pos: {
      par: spec.map(([, p]) => (p ? idx[p] : -1)),
      col: spec.map(([, , c]) => c).join(''),
      arm: spec.map(([, , c]) => 'RGB'.indexOf(c)),
    },
  };
})();

test('position codes round-trip and reject junk', () => {
  const code = H.encode(FILM.pos);
  assert.deepEqual(H.decode(code), FILM.pos);
  for (const bad of ['', '1.0.R.0', '2.-1,1.RG.00', '1.-1.X.0', '2.-1,0.RG.01', '99999.-1.R.0']) assert.equal(H.decode(bad), null, bad);
});

test('the film: Blue goes out first, the race rule and the solver agree at every ply', () => {
  const st = H.start(FILM.pos);
  const script = ['rD', 'gF', 'bB', 'rE', 'gB', 'bD', 'rB', 'gD', 'bC', 'rC', 'gE', 'bA', 'rA', 'gC'];
  for (const name of script) {
    assert.ok(H.separated(st));
    assert.equal(H.raceLoser(st), 'B');
    assert.deepEqual(S.nextOut(S.prepare(st)), ['B']);
    assert.ok(H.cut(st, FILM.idx[name]));
  }
  // Blue had nothing at its turn and is out; then Red, to move with nothing, is out too. Green wins.
  assert.deepEqual(st.out, ['B', 'R']);
  assert.ok(st.over);
  assert.deepEqual(H.ranking(st), ['G', 'R', 'B']);
  assert.equal(H.planeName([5, 6, 4]), '+1 + |2');
});

test('the greedy green cut hands Green the loss', () => {
  const st = H.start(FILM.pos);
  for (const n of ['rD', 'gF', 'bB', 'rE']) H.cut(st, FILM.idx[n]);
  H.cut(st, FILM.idx.gC);
  assert.deepEqual(H.counts(st), [3, 2, 3]);
  assert.deepEqual(S.nextOut(S.prepare(st)), ['G']);
});

test('the kingmaker V: Red chooses who goes out', () => {
  const pos = { par: [-1, 0, -1, 2], col: 'RGRB', arm: [0, 0, 0, 0] };
  const st = H.start(pos);
  assert.ok(!H.separated(st));
  assert.deepEqual(S.nextOut(S.prepare(st)).sort(), ['B', 'G']);
  const P = S.prepare(st);
  assert.equal(S.safe(P, 'R'), true);
  assert.equal(S.safe(P, 'G'), false);
  assert.equal(S.safe(P, 'B'), false);
});

test('illegal cuts are refused; out-of-turn, dead and wrong-colour edges', () => {
  const st = H.start(FILM.pos);
  assert.equal(H.cut(st, FILM.idx.gA), null);   // green, but Red to move
  assert.equal(H.cut(st, 99), null);
  assert.ok(H.cut(st, FILM.idx.rB));             // drops rB, rD, rE
  assert.equal(st.turn, 'G');
  assert.deepEqual(H.counts(st), [2, 6, 4]);
});

test('forfeit freezes the edges and play continues between the other two', () => {
  const pos = { par: [-1, 0, -1, -1], col: 'RGGB', arm: [0, 0, 1, 2] };
  const st = H.start(pos);
  H.forfeit(st, 'R');
  assert.deepEqual(st.out, ['R']);
  assert.equal(st.turn, 'G');
  assert.equal(H.canCut(st, 0, 'R'), false);
  // the red edge still holds up green edge 1
  assert.ok(H.cut(st, 1));
  assert.equal(st.turn, 'B');
  assert.ok(H.cut(st, 3));
  assert.ok(H.cut(st, 2));    // Green
  assert.ok(st.over);         // Blue is to move with nothing
  assert.deepEqual(H.ranking(st), ['G', 'B', 'R']);
});

test('replay rebuilds a game from its record and rejects illegal records', () => {
  const st = H.replay(FILM.pos, [FILM.idx.rD, FILM.idx.gF, 'xB']);
  assert.deepEqual(st.out, ['B']);
  assert.throws(() => H.replay(FILM.pos, [FILM.idx.gF]));
});

test('Conway values of small two-colour stalks', () => {
  // after Blue is out: red edge with green on top, Red = Left. {0 | } ... check classic values.
  const mk = (col) => ({ par: col.split('').map((_, i) => i - 1), col, arm: col.split('').map(() => 0) });
  const val = (col, out = 'B') => { const st = H.start(mk(col)); H.forfeit(st, out); return S.conway(S.prepare(st)).value; };
  assert.equal(val('R'), 1);
  assert.equal(val('RR'), 2);
  assert.equal(val('RG'), 0.5);
  assert.equal(val('RGG'), 0.25);
  assert.equal(val('RGR'), 0.75);
  assert.equal(val('GR'), -0.5);
  assert.equal(S.fraction(-0.75), '−3/4');
  assert.equal(S.simplest(-Infinity, 0), -1);
  assert.equal(S.simplest(0.5, 1), 0.75);
});

test('the generator is deterministic, symmetric, stacks colours, and sizes as asked', () => {
  for (let seed = 1; seed <= 200; seed++) {
    const a = H.generate(seed, 5), b = H.generate(seed, 5);
    assert.deepEqual(a, b);
    assert.ok(H.validate(a));
    assert.ok(H.isSymmetric(a), `seed ${seed}`);
    assert.equal(a.par.length, 15);
    assert.ok(!H.separated(H.start(a)));
  }
  assert.ok(!H.isSymmetric({ par: [-1, -1], col: 'RG', arm: [0, 1] }));
});

test('a symmetric separated tree is a zero: the first player goes out', () => {
  const pos = H.symmetric({ par: [-1, 0, 0, 2], col: 'RRRR' });
  assert.equal(H.raceLoser(H.start(pos)), 'R');
  assert.deepEqual(S.nextOut(S.prepare(H.start(pos))), ['R']);
});
