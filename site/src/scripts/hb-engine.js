// Web Worker: the exact solver off the main thread.
//   { id, op: 'analyse', code, actions, until }        -> { id, result }   the panel and the board marks
//   { id, op: 'review',  code, actions, until }        -> { id, result }   a mark for every cut of a line
//   { id, op: 'playout', code, until, seed, levels }   -> { id, result }   a whole game between bots (previews)
//   { id, op: 'puzzle', seed }                         -> { id, result }   a "find the only cut" puzzle
// One solver memo is kept per position and rules, so stepping through a line re-uses earlier work.
import * as H from './hb.js';
import { analyse, review, botMove, Solver, prepare, findPuzzle } from './hb-solve.js';

const BUDGET = 1500000;
let cache = { key: null, solver: null };

function solverFor(code, until, st) {
  const key = `${code}|${until}`;
  if (cache.key !== key || !cache.solver || cache.solver.memo.size > BUDGET * 0.9) cache = { key, solver: new Solver(prepare(H.start(H.decode(code), until)), { budget: BUDGET }) };
  // the memo is keyed by alive edges, turn and live players, so it is valid for any state of this position
  return cache.solver;
}

self.onmessage = (ev) => {
  const { id, op = 'analyse', code, actions = [], until = 'last', seed = 1, levels = ['strong', 'strong', 'strong'] } = ev.data || {};
  try {
    if (op === 'puzzle') { self.postMessage({ id, result: findPuzzle(seed) }); return; }
    const pos = H.decode(code);
    if (!pos) throw new Error('not a position');
    let result;
    if (op === 'analyse') {
      const st = H.replay(pos, actions, true, until);
      result = analyse(st, { budget: BUDGET, solver: st.over ? null : solverFor(code, until, st) });
    } else if (op === 'review') {
      result = review(code, actions, until, { budget: BUDGET });
    } else if (op === 'playout') {
      const st = H.start(pos, until);
      const rand = H.rng(seed);
      const acts = [];
      while (!st.over && acts.length < 400) {
        const e = botMove(st, levels['RGB'.indexOf(st.turn)], rand, { budget: 200000 });
        if (e === null) break;
        H.cut(st, e);
        acts.push(e);
      }
      result = acts;
    }
    self.postMessage({ id, result });
  } catch (e) {
    self.postMessage({ id, error: String((e && e.message) || e) });
  }
};
