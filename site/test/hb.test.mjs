// node --test site/test   (no dependencies)
import test from 'node:test';
import assert from 'node:assert/strict';
import * as H from '../src/scripts/hb.js';
import * as S from '../src/scripts/hb-solve.js';
import * as PL from '../src/scripts/plec.js';

// The film's tree (hackenbush/film/verify_h3.py MAIN): red limb 5, green 6, blue 4, all separated.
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
  assert.equal(PL.name([5, 6, 4]), '+1 + |2');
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

// ------------------------------------------------------------------ variants, records, the rank-aware solver
const orders = (pos, until = 'last', acts = []) => {
  const st = H.replay(pos, acts, true, until);
  return S.analyse(st).orders;
};

test('rank-aware solver: separated stalks give one forced order, and match the race rule', () => {
  // <3,2,1>: Blue runs out first, then Green, Red wins.
  const pos = H.stalks([3, 2, 1]);
  assert.deepEqual(orders(pos), ['RGB']);
  assert.equal(H.raceLoser(H.start(pos)), 'B');
  // a symmetric zero: Red, to move, goes out first; then Green moves first against Blue and loses.
  assert.deepEqual(orders(H.stalks([2, 2, 2])), ['BGR']);
});

test('rank-aware solver: the kingmaker V leaves Red the choice of who is last', () => {
  const pos = { par: [-1, 0, -1, 2], col: 'RGRB', arm: [0, 0, 0, 0] };
  const o = orders(pos);
  assert.ok(o.length > 1, 'more than one possible order');
  assert.ok(o.every((s) => s[0] === 'R'), 'Red wins whatever it chooses');
  assert.deepEqual(new Set(o.map((s) => s[2])), new Set(['G', 'B']));
});

test('rank-aware solver agrees with brute force on random small positions', () => {
  // brute force: the same model, written as plain recursion over game states
  const brute = (st) => {
    if (st.over) return [H.ranking(st).filter((c) => !st._outBefore.includes(c)).join('')];
    const pts = H.rulesOf(st.until).points;
    const live = H.remaining(st);
    let best = -1, keep = [];
    for (let e = 0; e < st.alive.length; e++) {
      if (!H.canCut(st, e)) continue;
      const nx = H.replay(st.pos, [...st._acts, e], true, st.until);
      nx._acts = [...st._acts, e]; nx._outBefore = st._outBefore;
      const o = brute(nx);
      const sure = Math.min(...o.map((s) => pts[s.indexOf(st.turn)]));
      if (sure > best) { best = sure; keep = [o]; } else if (sure === best) keep.push(o);
    }
    void live;
    return [...new Set(keep.flat())].sort();
  };
  for (let seed = 1; seed <= 40; seed++) {
    for (const until of ['last', 'first']) {
      const pos = H.generate(seed, 3, { neutral: seed % 3 === 0 ? 1 : 0, shape: ['bush', 'stalks', 'tangle'][seed % 3] });
      const st = H.start(pos, until);
      st._acts = []; st._outBefore = [];
      const want = brute(st).map((s) => (until === 'first' ? s.slice(0, 2).split('').sort().join('') + s[2] : s)).sort();
      const got = orders(pos, until).map((s) => (until === 'first' ? s.slice(0, 2).split('').sort().join('') + s[2] : s));
      assert.deepEqual([...new Set(got)].sort(), [...new Set(want)].sort(), `seed ${seed} ${until}`);
    }
  }
});

test('first-out rules: the game ends at the first player out, the other two share the win', () => {
  const pos = H.stalks([2, 1, 3]);
  const st = H.start(pos, 'first');
  // stalks: red 0-1, green 2, blue 3-4-5. Everyone cuts a tip.
  H.cut(st, 1); H.cut(st, 2);   // R, G
  H.cut(st, 5);                 // B
  H.cut(st, 0);                 // R: now Green, to move, has nothing
  assert.ok(st.over);
  assert.deepEqual(st.out, ['G']);
  const p = H.points(st);
  assert.equal(p.G, 0); assert.equal(p.R, 1); assert.equal(p.B, 1);
});

test('grey edges: anyone may cut them, symmetry keeps them grey, and there is no exact value', () => {
  const pos = { par: [-1, 0, -1], col: 'NRG', arm: [0, 0, 1] };
  const st = H.start(pos);
  assert.ok(H.canCut(st, 0));          // Red cuts grey
  assert.ok(!H.separated(st));
  assert.equal(H.greyCount(st), 1);
  const g = H.generate(11, 4, { neutral: 2 });
  assert.ok(H.isSymmetric(g));
  assert.equal([...g.col].filter((c) => c === 'N').length, 6);
  // two left with a grey edge: no Conway number, but the solver still answers
  const two = H.start({ par: [-1, -1, -1], col: 'RNG', arm: [0, 1, 2] });
  H.forfeit(two, 'B');
  assert.equal(S.conway(S.prepare(two)), null);
  assert.ok(S.analyse(two).orders.length >= 1);
});

test('frozen edges: the last two still play a number (an uncuttable edge glues its ends)', () => {
  // green stalk G-R on red's arm, Blue leaves: the frozen... here Red leaves, its edge holds up green
  const st = H.start({ par: [-1, 0, -1], col: 'RGB', arm: [0, 0, 2] });
  H.forfeit(st, 'R');
  const v = S.conway(S.prepare(st));
  assert.equal(v.value, 0);   // one green, one blue: glued, it is G vs B one each, Green to move loses
});

test('records: export, import and refuse junk', () => {
  const pos = H.generate(3, 4);
  const code = H.encode(pos);
  const st = H.start(pos);
  const acts = [];
  for (let k = 0; k < 4; k++) { const e = st.alive.findIndex((a, i) => a && H.canCut(st, i)); H.cut(st, e); acts.push(e); }
  const rec = H.toRecord({ code, actions: acts, players: { R: 'ana' }, cursor: 2 });
  assert.equal(rec.format, 'pleccative-hackenbush');
  assert.equal(rec.notation.length, 4);
  const back = H.fromRecord(JSON.stringify(rec));
  assert.equal(back.code, code); assert.deepEqual(back.actions, acts); assert.equal(back.cursor, 2);
  assert.throws(() => H.fromRecord('nope'), /JSON/);
  assert.throws(() => H.fromRecord({ position: code, moves: [999] }), /move/);
  assert.throws(() => H.fromRecord({ position: code, moves: [acts[1]] }), /replay/);
});

test('editor operations: grow, prune and symmetrise give valid positions', () => {
  let p = { par: [-1], col: 'R', arm: [1] };
  p = H.grow(p, 0, 'G'); p = H.grow(p, 0, 'B'); p = H.grow(p, 1, 'N');
  assert.ok(H.validate(p));
  const q = H.prune(p, 1);
  assert.deepEqual(q, { par: [-1, 0], col: 'RB', arm: [1, 1] });
  const s = H.symmetrise(p, 1);
  assert.ok(H.validate(s) && H.isSymmetric(s));
  assert.equal(s.par.length, 12);
});

test('review marks a cut that throws away sure points', () => {
  // film tree, the greedy green cut gC at ply 4 drops Green from safe to out first
  const acts = ['rD', 'gF', 'bB', 'rE', 'gC'].map((n) => FILM.idx[n]);
  const marks = S.review(H.encode(FILM.pos), acts);
  assert.equal(marks.length, 5);
  assert.equal(marks[4].mover, 'G');
  assert.ok(marks[4].drop > 0, JSON.stringify(marks[4]));
  assert.equal(marks[0].drop, 0);
});

test('bots only ever make legal cuts, and a strong bot never throws away sure points', () => {
  for (let seed = 1; seed <= 30; seed++) {
    const pos = H.generate(seed, 3);
    const st = H.start(pos);
    const rand = H.rng(seed);
    while (!st.over) {
      const level = st.turn === 'R' ? 'strong' : 'easy';
      const before = level === 'strong' ? S.analyse(st) : null;
      const e = S.botMove(st, level, rand);
      assert.ok(H.canCut(st, e), `seed ${seed}`);
      if (before) assert.equal(before.cuts.find((c) => c.e === e).verdict === 'worse', false);
      H.cut(st, e);
    }
  }
});

test('every rule window replays legally under its rules, and the stalks link value is the recipe', async () => {
  const { DEMOS } = await import('../src/scripts/hb-demos.js');
  for (const d of DEMOS) {
    for (let k = 0; k < 2; k++) {
      const s = d.script.call(d);
      assert.ok(H.validate(s.pos), d.id);
      const st = H.start(s.pos, s.until);
      for (const a of s.actions) assert.notEqual(H.apply(st, a, true), null, `${d.id}: ${a}`);
      assert.ok(s.captions.length <= s.actions.length + 1, d.id);
    }
  }
  const st = H.start(H.stalks([3, 1, 0]));
  assert.deepEqual(PL.reduce(H.counts(st)), [3, 1, 0]);
  assert.ok(H.separated(st));
});

test('ratings: pairwise Elo from the finishing order', async () => {
  const { rate } = await import('../src/scripts/hb-rating.js');
  const p = (rating, games = 20) => ({ id: 'x', rating, games });
  const even = rate([p(1200), p(1200), p(1200)]);
  assert.deepEqual(even, [12, 0, -12]);                      // two wins, a win and a loss, two losses
  assert.equal(Math.round(even.reduce((a, b) => a + b, 0)), 0);
  const first = rate([p(1200), p(1200), p(1200)], 'first');   // only last place loses
  assert.ok(first[0] === first[1] && first[0] > 0 && first[2] < 0);
  const upset = rate([p(1000), p(1400), p(1400)]);
  assert.ok(upset[0] > 12 && upset[2] < -12);
  const bots = rate([{ bot: 'strong', rating: 1500, games: 99 }, p(1200, 0), { bot: 'easy', rating: 900, games: 99 }]);
  assert.equal(bots[0], 0); assert.equal(bots[2], 0);
  assert.ok(Math.abs(bots[1]) < 20);
});

test('daily puzzles: the same for everyone, and exactly one cut keeps the points', async () => {
  const { findPuzzle, daySeed, analyse } = await import('../src/scripts/hb-solve.js');
  for (const day of ['2026-12-05', '2027-01-01', '2027-02-28']) {
    const a = findPuzzle(daySeed(day)), b = findPuzzle(daySeed(day));
    assert.deepEqual(a, b);
    const st = H.replay(H.decode(a.code), a.actions, false, a.until);
    assert.equal(st.turn, a.turn);
    const r = analyse(st);
    const keep = r.cuts.filter((c) => c.sure === r.best);
    assert.equal(keep.length, 1); assert.equal(keep[0].e, a.answer); assert.ok(r.best >= 1);
  }
});

test('colour mixing: tangled never repeats a colour up a branch, calm runs longest, all symmetric', () => {
  const sameAsParent = (pos) => pos.par.filter((p, i) => p >= 0 && pos.col[p] === pos.col[i]).length / pos.par.length;
  const avg = { calm: 0, mixed: 0, tangled: 0 };
  for (let seed = 1; seed <= 60; seed++) {
    for (const shape of ['bush', 'stalks']) for (const mix of ['calm', 'mixed', 'tangled']) {
      const pos = H.generate(seed, 6, { shape, mix });
      assert.ok(H.validate(pos) && H.isSymmetric(pos), `${shape}/${mix}/${seed}`);
      if (mix === 'tangled') assert.equal(sameAsParent(pos), 0);
      avg[mix] += sameAsParent(pos);
    }
  }
  assert.ok(avg.calm > avg.mixed && avg.mixed > avg.tangled);
  // the old third shape still opens: bushes with tangled colours
  assert.deepEqual(H.generate(7, 5, { shape: 'tangle' }), H.generate(7, 5, { shape: 'bush', mix: 'tangled' }));
});
