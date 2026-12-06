// The playground's Arms operations, checked by brute force: every identity and inverse it shows is the true one.
// (engines.test.mjs checks the same functions against the Python reference; this checks them against the definitions.)
import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as M from '../src/scripts/playmath.js';

const key = (x) => (M.isZero(x) ? '0' : `${['+', '|', '−'][x.arm]}${x.size}`);
const keys = (xs) => xs.map(key).sort();
// every Arms number with size 0, 0.5, 1, …, 12
const ALL = [M.A(0, 0)];
for (let arm = 0; arm < 3; arm++) for (let k = 1; k <= 24; k++) ALL.push(M.A(arm, k / 2));
const SMALL = ALL.filter((x) => x.size <= 5);
const combine = (x, y) => M.tug(x, y).z;

test('0 is the identity for ◎, and one example forces it', () => {
  for (const x of ALL) assert.equal(key(combine(x, M.A(0, 0))), key(x));
  for (const x of SMALL.filter((v) => !M.isZero(v))) {
    const es = ALL.filter((e) => M.same(combine(x, e), x));
    assert.deepEqual(keys(es), ['0'], `x ◎ e = x with x = ${key(x)}`);
  }
  assert.deepEqual(keys(ALL.filter((e) => M.same(combine(e, e), e))), ['0'], 'only 0 is idempotent');
});

test('separation x ⊖ y is exactly every z with y ◎ z = x', () => {
  for (const x of SMALL) for (const y of SMALL) {
    const want = ALL.filter((z) => M.same(combine(y, z), x));
    assert.deepEqual(keys(M.undo(x, y)), keys(want), `${key(x)} ⊖ ${key(y)}`);
    assert.ok(want.length >= 1 && want.length <= 2, 'always one or two answers');
  }
});

test('opposites: two for every nonzero number, and no choice undoes itself', () => {
  for (const x of SMALL.filter((v) => !M.isZero(v))) {
    const opp = M.undo(M.A(0, 0), x);
    assert.equal(opp.length, 2);
    assert.deepEqual(keys(opp), keys([M.armsMul(M.A(1, 1), x), M.armsMul(M.A(2, 1), x)]), 'the opposites are |1 × x and −1 × x');
  }
  // pick one opposite for +1, |1, −1 in every possible way: some number's opposite's opposite is not itself
  const units = [0, 1, 2].map((a) => M.A(a, 1));
  for (const c of [0, 1, 2].flatMap((p) => [0, 1, 2].flatMap((q) => [0, 1, 2].map((r) => [p, q, r])))) {
    if (c.some((t, a) => t === a)) continue; // an opposite is on another ray
    const n = (x) => units[c[x.arm]];
    assert.ok(units.some((u) => !M.same(n(n(u)), u)), `choice ${c}`);
  }
});

test('× has +1 as identity and exactly one inverse', () => {
  const one = M.A(0, 1);
  for (const x of SMALL) assert.equal(key(M.armsMul(x, one)), key(x));
  for (const x of SMALL.filter((v) => !M.isZero(v))) {
    const inv = M.armsInv(x);
    assert.equal(key(M.armsMul(x, inv)), '+1');
    assert.equal(key(M.armsMul(inv, x)), '+1');
    const all = [0, 1, 2].map((a) => M.A(a, 1 / x.size)).filter((z) => key(M.armsMul(x, z)) === '+1');
    assert.equal(all.length, 1, 'unique');
  }
  assert.throws(() => M.armsInv(M.A(0, 0)));
});

test('roots: one square root, cube roots only on +', () => {
  for (const x of SMALL) {
    const r = M.armsSqrt(x);
    assert.ok(M.same(M.armsMul(r, r), x), `√${key(x)}`);
    const squares = ALL.filter((z) => M.same(M.armsMul(z, z), x));
    if (Number.isInteger(r.size * 2)) assert.equal(squares.length, 1, `exactly one square root of ${key(x)}`);
    const cs = M.armsCbrt(x);
    for (const c of cs) assert.ok(M.same(M.armsMul(c, M.armsMul(c, c)), x));
    assert.equal(cs.length, M.isZero(x) ? 1 : x.arm === 0 ? 3 : 0);
  }
});

const ev = (e, m = 'arms') => keys(M.evaluate(e, m).values.map((v) => (v.k === 'A' ? v : M.snap(v))));
test('the expression language', () => {
  assert.deepEqual(ev('|1 ⊖ |2'), ['+1', '−1']);
  assert.deepEqual(ev('|1 − |2'), ['+1', '−1']);
  assert.deepEqual(ev('+3 ⊖ −2'), ['+5']);
  assert.deepEqual(ev('opp(+4)'), ['|4', '−4']);
  assert.deepEqual(ev('opp(0)'), ['0']);
  assert.deepEqual(ev('|4 × inv(|4)'), ['+1']);
  assert.deepEqual(ev('(+1 ◎ |1) ◎ −1'), ['−1']);
  assert.deepEqual(ev('+1 ◎ (|1 ◎ −1)'), ['+1']);
  assert.deepEqual(ev('[−5, +1, |1]'), ['−4']);
  assert.deepEqual(ev('[+2, |2, −2, +3]'), ['+3'], 'a balanced triple changes nothing');
  assert.deepEqual(ev('[|1 ⊖ |2, |1]'), ['0'], 'every choice of a two-valued argument is summed');
  assert.deepEqual(ev('[|1 ⊖ |2, +1]'), ['+2', '0']);
  assert.deepEqual(ev('(|1 ⊖ |2) ◎ |2'), ['|1'], 'each answer of a separation combines back');
  assert.equal(M.evaluate('3 ⊖ 1', 'plane').values.length, 1, 'in the Plane separation has one answer');
  assert.throws(() => M.evaluate('|²5', 'arms'), /blue ray is written −/);
  assert.throws(() => M.evaluate('−|5', 'arms'), /One sign each/);
});
