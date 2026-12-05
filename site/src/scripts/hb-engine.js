// Web Worker: runs the exact solver off the main thread. In: { id, code, actions }. Out: { id, result }.
import * as H from './hb.js';
import { analyse } from './hb-solve.js';

self.onmessage = (ev) => {
  const { id, code, actions } = ev.data || {};
  try {
    const pos = H.decode(code);
    const st = H.replay(pos, actions || [], true);
    self.postMessage({ id, result: analyse(st) });
  } catch (e) {
    self.postMessage({ id, error: String(e && e.message || e) });
  }
};
