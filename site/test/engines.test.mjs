// The site's Arms engines must agree with the Python reference (code/pleccative.py).
// Reference answers: site/test/vectors.json, written by `python tools/vectors.py`.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import * as AR from '../src/scripts/arms.js';
import * as PM from '../src/scripts/playmath.js';

const V = JSON.parse(readFileSync(new URL('./vectors.json', import.meta.url), 'utf8'));
const key = (x) => (x.size === 0 ? '0' : `${x.arm}:${x.size}`);
const ref = ([arm, size]) => (size === 0 ? '0' : `${arm}:${size}`);
const engines = {
  'arms.js': {
    mk: (a) => AR.num(a[0], a[1]),
    combine: (x, y) => AR.combine(x, y).z,
    multiply: AR.multiply,
    anticombine: (b, a) => AR.undo(b, a),
    flat: (xs) => AR.fairTotal(xs).z,
  },
  'playmath.js': {
    mk: (a) => PM.A(a[0], a[1]),
    combine: (x, y) => PM.tug(x, y).z,
    multiply: PM.armsMul,
    anticombine: (b, a) => PM.undo(b, a),
    flat: (xs) => PM.fair(xs),
  },
};

for (const [name, E] of Object.entries(engines)) {
  test(`${name}: combine matches the Python reference`, () => {
    for (const [x, y, z] of V.combine) assert.equal(key(E.combine(E.mk(x), E.mk(y))), ref(z), `${x} ◎ ${y}`);
  });
  test(`${name}: multiply matches`, () => {
    for (const [x, y, z] of V.multiply) assert.equal(key(E.multiply(E.mk(x), E.mk(y))), ref(z), `${x} × ${y}`);
  });
  test(`${name}: anticombination matches (every x with a ◎ x = b)`, () => {
    for (const [b, a, zs] of V.anticombine) {
      const got = E.anticombine(E.mk(b), E.mk(a)).map(key).sort();
      assert.deepEqual(got, zs.map(ref).sort(), `${b} ⊖ ${a}`);
    }
  });
  test(`${name}: flat sums match`, () => {
    for (const [xs, z] of V.flat) assert.equal(key(E.flat(xs.map(E.mk))), ref(z), JSON.stringify(xs));
  });
}
