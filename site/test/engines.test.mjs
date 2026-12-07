// The site's triaxial engine must agree with the Python reference (code/pleccative.py).
// Reference answers: site/test/vectors.json, written by `python tools/vectors.py`.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import * as T from '../src/scripts/triaxial.js';

const V = JSON.parse(readFileSync(new URL('./vectors.json', import.meta.url), 'utf8'));
const key = (x) => (x.m === 0 ? '0' : `${x.s}:${x.m}`);
const ref = ([ray, size]) => (size === 0 ? '0' : `${ray}:${size}`);
const engines = {
  'triaxial.js': {
    mk: (a) => T.num(a[0], a[1]),
    combine: T.add,
    multiply: T.fu,
    anticombine: (b, a) => T.se(b, a),
    flat: (xs) => T.flat(xs).z,
  },
};

for (const [name, E] of Object.entries(engines)) {
  test(`${name}: combine matches the Python reference`, () => {
    for (const [x, y, z] of V.combine) assert.equal(key(E.combine(E.mk(x), E.mk(y))), ref(z), `${x} ⊕ ${y}`);
  });
  test(`${name}: fusion matches`, () => {
    for (const [x, y, z] of V.multiply) assert.equal(key(E.multiply(E.mk(x), E.mk(y))), ref(z), `${x} ⊗ ${y}`);
  });
  test(`${name}: separation matches (every x with a ⊕ x = b)`, () => {
    for (const [b, a, zs] of V.anticombine) {
      const got = E.anticombine(E.mk(b), E.mk(a)).map(key).sort();
      assert.deepEqual(got, zs.map(ref).sort(), `${b} ⊖ ${a}`);
    }
  });
  test(`${name}: flat sums match`, () => {
    for (const [xs, z] of V.flat) assert.equal(key(E.flat(xs.map(E.mk))), ref(z), JSON.stringify(xs));
  });
}
