// The little rule windows on the Hackenbush page: each is a tiny scripted game with a caption per move.
// Data only (no DOM), so test/hb.test.mjs can check every script replays under the rules it claims to show.
// Captions are our own HTML; .r .g .b colour a word.
import * as H from './hb.js';
import { prepare, conway, fraction, botMove } from './hb-solve.js';

const R = '<span class="r">Red</span>', G = '<span class="g">Green</span>', B = '<span class="b">Blue</span>';
const NAMES = { R, G, B };

export const DEMOS = [
  {
    id: 'cut',
    title: 'Cut, and it falls',
    blurb: 'On your turn, cut one edge of your colour. Whatever is no longer joined to the ground falls with it.',
    script: () => ({
      // red root holding green and blue; a green edge holding red; two blue edges
      pos: { par: [-1, 0, 0, -1, 3, -1, 5], col: 'RGBGRBB', arm: [0, 0, 0, 1, 1, 2, 2] },
      actions: [0, 3, 6],
      captions: [
        `${R} moves first, then ${G}, then ${B}: the way × | turns the arms.`,
        `${R} cuts its edge. The green and blue edges it held up fall too.`,
        `${G} cuts its edge, and takes ${R}’s last edge down with it.`,
        `${B} cuts a tip. ${R} and ${G} have nothing left to cut: both are out, and ${B} wins.`,
      ],
    }),
  },
  {
    id: 'out',
    title: 'Nothing to cut: you’re out',
    blurb: 'If you have nothing to cut on your turn, you are out. The others play on until one is left standing.',
    script: () => ({
      pos: H.stalks([2, 1, 2]),
      actions: [1, 2, 4, 0, 3],
      captions: [
        `Three stalks: ${R} 2, ${G} 1, ${B} 2. Separated colours are a race, decided by counting.`,
        undefined,
        `${G} has cut its only edge.`,
        undefined,
        `${G}, to move, has nothing: ${G} is out, third.`,
        `${R} has nothing on its turn: second. ${B} is the last one standing.`,
      ],
      pauses: { 4: 900 },
    }),
  },
  {
    id: 'kingmaker',
    title: 'The kingmaker',
    blurb: 'Stack colours and one player can choose which of the others goes out. That is what breaks the counting.',
    flip: 0,
    script() {
      this.flip ^= 1;
      const e = this.flip ? 0 : 2;
      const victim = this.flip ? G : B;
      return {
        pos: { par: [-1, 0, -1, 2], col: 'RGRB', arm: [1, 1, 2, 2] },
        actions: [e],
        captions: [
          `Two red edges, one holding up ${G}, one holding up ${B}. ${R} to move.`,
          `${R} cut under ${victim}: ${victim} has nothing left, so it is out at its turn. ${R} chose. Click for the other choice.`,
        ],
      };
    },
  },
  {
    id: 'grey',
    title: 'Grey edges are anyone’s',
    blurb: 'A variant: grey edges belong to nobody, so any player may cut them, as green edges do in Conway’s Hackenbush Hotchpotch.',
    script: () => ({
      pos: { par: [-1, 0, 0, -1, -1, 4], col: 'NRBGBR', arm: [0, 0, 0, 1, 2, 2] },
      actions: [5, 0, 4],
      captions: [
        'A grey edge holds up a red and a blue edge.',
        `${R} cuts a red tip.`,
        `${G} cuts the grey edge: ${R} and ${B} each lose an edge.`,
        `${B} cuts its last edge. ${R}, to move, has nothing: out. ${G} beats ${B} on the next turn.`,
      ],
    }),
  },
  {
    id: 'frozen',
    title: 'Leaving freezes your edges',
    blurb: 'If a player resigns, runs out of time or leaves, their edges stay on the board, frozen: nobody may cut them, but they still fall.',
    script: () => ({
      pos: { par: [-1, 0, -1, -1, 3], col: 'RBBGR', arm: [0, 0, 2, 1, 1] },
      actions: ['xB', 0, 3],
      captions: [
        `${R} and ${B} share a branch; ${G} holds up a red edge.`,
        `${B} leaves. Its edges stay, dashed and frozen.`,
        `${R} cuts beneath a frozen blue edge, and it falls.`,
        `${G} cuts its edge and the red edge above falls: ${R} is out, ${G} wins.`,
      ],
      pauses: { 1: 600 },
    }),
  },
  {
    id: 'conway',
    title: 'Two left: Conway’s numbers',
    blurb: 'Once one player is out, the other two play Conway’s Hackenbush. Every position is a number: positive, the earlier colour wins.',
    seed: 1,
    script() {
      const pos = { par: [-1, 0, 1, -1, 3, -1], col: 'RGRGGB', arm: [0, 0, 0, 1, 1, 2] };
      const st = H.start(pos);
      const actions = ['xB'];
      H.apply(st, 'xB');
      const rand = H.rng(this.seed++);
      while (!st.over && actions.length < 12) { const e = botMove(st, 'strong', rand); actions.push(e); H.cut(st, e); }
      const captions = [`${R}, ${G} and ${B}. ${B} is about to leave.`];
      const s2 = H.start(pos);
      actions.forEach((a, k) => {
        H.apply(s2, a, true);
        if (s2.over) { captions[k + 1] = `${NAMES[H.ranking(s2)[0]]} wins, as the number said.`; return; }
        const v = conway(prepare(s2));
        if (!v) return;
        const who = v.value > 0 ? NAMES[v.left] : v.value < 0 ? NAMES[v.right] : `whoever moves second`;
        captions[k + 1] = `Value ${fraction(v.value)} for ${NAMES[v.left]} against ${NAMES[v.right]}: ${who} wins.`;
      });
      return { pos, actions, captions, pauses: { 1: 800 } };
    },
  },
];
