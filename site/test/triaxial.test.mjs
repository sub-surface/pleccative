// The triaxial engine (src/scripts/triaxial.js), checked against the definitions by brute force and against the
// paper's theorems. engines.test.mjs checks the same functions against the Python reference.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as T from '../src/scripts/triaxial.js';

const key = (x) => T.show(x);
const keys = (xs) => xs.map(key).sort();
// every number with magnitude 0, 0.5, 1, …, 12
const ALL = [T.ZERO];
for (let s = 0; s < 3; s++) for (let k = 1; k <= 24; k++) ALL.push(T.num(s, k / 2));
const SMALL = ALL.filter((x) => x.m <= 5);

test('0 is the identity for ⊕, and one example forces it', () => {
  for (const x of ALL) assert.equal(key(T.add(x, T.ZERO)), key(x));
  for (const x of SMALL.filter((v) => !T.isZero(v))) {
    assert.deepEqual(keys(ALL.filter((e) => T.same(T.add(x, e), x))), ['0'], `x ⊕ e = x with x = ${key(x)}`);
  }
});

test('separation a ⊖ b is exactly every x with b ⊕ x = a (Theorem 4.2)', () => {
  for (const a of SMALL) for (const b of SMALL) {
    const want = ALL.filter((x) => T.same(T.add(b, x), a));
    assert.deepEqual(keys(T.se(a, b)), keys(want), `${key(a)} ⊖ ${key(b)}`);
    assert.ok(want.length >= 1 && want.length <= 2);
  }
});

test('fusion: a group on the nonzero numbers, distributing over ⊕ (Theorem 5.3)', () => {
  for (const a of SMALL) for (const b of SMALL) {
    assert.equal(key(T.fu(a, b)), key(T.fu(b, a)));
    for (const c of SMALL) assert.ok(T.same(T.fu(a, T.add(b, c)), T.add(T.fu(a, b), T.fu(a, c))), `${key(a)} ⊗ (${key(b)} ⊕ ${key(c)})`);
    if (!T.isZero(b)) assert.ok(T.same(T.fu(T.fi(a, b), b), a));
  }
  assert.equal(key(T.fu(T.num(2, 1), T.num(2, 1))), '|1', '−1 ⊗ −1 = |1');
});

test('the middle-weight criterion (Theorem 3.7)', () => {
  const ms = [1, 2, 3, 5];
  for (const A of ms) for (const B of ms) for (const C of ms) for (const [p, q, r] of [[0, 1, 2], [0, 2, 1], [1, 0, 2]]) {
    const a = T.num(p, A), b = T.num(q, B), c = T.num(r, C);
    const assoc = T.same(T.add(T.add(a, b), c), T.add(a, T.add(b, c)));
    assert.equal(assoc, B >= A + C, `${key(a)}, ${key(b)}, ${key(c)}`);
  }
});

test('the bracket gap: every bracketing is min magnitude away from the flat sum (Theorem 3.12)', () => {
  const ms = [1, 2, 4, 7];
  for (const A of ms) for (const B of ms) for (const C of ms) {
    const xs = [T.num(0, A), T.num(1, B), T.num(2, C)];
    const f = T.flat(xs).z;
    for (const b of T.bracketings(xs)) assert.equal(T.dist(b.z, f), Math.min(A, B, C));
    // and in any order
    const ys = [xs[2], xs[0], xs[1]];
    assert.equal(key(T.flat(ys).z), key(f));
  }
});

test('powers and roots', () => {
  for (const a of SMALL.filter((x) => !T.isZero(x))) {
    for (const n of [1, 2, 4, 5]) assert.equal(T.roots(a, n).length, 1, `${n}th root of ${key(a)} is unique`);
    assert.equal(T.roots(a, 3).length, a.s === 0 ? 3 : 0);
    for (const n of [1, 2, 4, 5]) assert.ok(T.same(T.pow(T.roots(a, n)[0], n), a));
    assert.ok(T.same(T.pow(a, -1), T.inv(a)));
  }
});

test('the flat exponential vanishes at r = 2π(2m+1)/(3√3) on |, and is e^r on + (Theorem 10.2)', () => {
  for (const m of [0, 1, 2]) {
    const r = (2 * Math.PI * (2 * m + 1)) / (3 * Math.sqrt(3));
    assert.ok(T.flatExp(T.num(1, r)).z.m < 1e-9, `E(|${r})`);
  }
  assert.ok(Math.abs(T.flatExp(T.num(0, 2)).z.m - Math.exp(2)) < 1e-9);
  assert.ok(T.flatExp(T.num(1, 3)).z.m <= Math.exp(-1.5) + 1e-12, 'magnitude at most e^(−r/2)');
});

const ev = (e) => keys(T.evaluate(e).values);
test('the expression language', () => {
  assert.deepEqual(ev('+5 ⊕ |7'), ['|2']);
  assert.deepEqual(ev('+5 + |7'), ['|2'], 'binary + is combination');
  assert.deepEqual(ev('|1 ⊖ |2'), ['+1', '−1']);
  assert.deepEqual(ev('|1 − |2'), ['+1', '−1'], 'binary − is separation');
  assert.deepEqual(ev('+3 ⊖ −2'), ['+5']);
  assert.deepEqual(ev('opp(+4)'), ['|4', '−4']);
  assert.deepEqual(ev('opp(0)'), ['0']);
  assert.deepEqual(ev('|4 ⊗ inv(|4)'), ['+1']);
  assert.deepEqual(ev('−1 × −1'), ['|1']);
  assert.deepEqual(ev('(+1 ⊕ |1) ⊕ −1'), ['−1']);
  assert.deepEqual(ev('+1 ⊕ (|1 ⊕ −1)'), ['+1']);
  assert.deepEqual(ev('[−5, +1, |1]'), ['−4']);
  assert.deepEqual(ev('[+2, |2, −2, +3]'), ['+3'], 'a balanced triple changes nothing');
  assert.deepEqual(ev('[|1 ⊖ |2, +1]'), ['+2', '0'], 'every choice of a two-valued argument is summed');
  assert.deepEqual(ev('(|1 ⊖ |2) ⊕ |2'), ['|1'], 'each answer of a separation combines back');
  assert.deepEqual(ev('brackets(+1, −1, +1, |1)'), ['0'], 'all five bracketings agree');
  assert.deepEqual(ev('[+1, −1, +1, |1]'), ['+1'], '… but the flat sum differs');
  assert.deepEqual(ev('√(−1)'), ['|1']);
  assert.deepEqual(ev('∛8'), ['+2', '|2', '−2']);
  assert.deepEqual(ev('∛|8'), []);
  assert.deepEqual(ev('|2^-1'), ['−1/2']);
  assert.deepEqual(ev('|4^(1, 0.5)'), ['|2'], 'an exponent pair');
  assert.deepEqual(ev('|1/3 ⊕ +2/3'), ['+1/3']);
  assert.throws(() => T.evaluate('−|5'), /One sign each/);
  assert.throws(() => T.evaluate('|(1 ⊕ 2)'), /belongs to a magnitude/);
  assert.throws(() => T.evaluate('foo(1)'), /Unknown word/);
});
