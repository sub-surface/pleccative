// Ratings for three-player Hackenbush, the pure part (the store is worker/hb-ratings.js). See that file's header.
export const START = 1200;
export const BOT_RATING = { easy: 900, strong: 1500 };
const PROVISIONAL = 12;

export async function playerId(key) {
  const k = (key || '').toString().replace(/[^a-f0-9]/gi, '').slice(0, 64);
  if (k.length < 24) return null;
  const d = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(`hb-player:${k}`));
  return [...new Uint8Array(d)].slice(0, 8).map((b) => b.toString(16).padStart(2, '0')).join('');
}

/**
 * New ratings for one game. `players` in finishing order (first place first), each { id | bot, rating, games }.
 * Returns the change for each, in the same order. Pure, so the tests can check it.
 */
export function rate(players, until = 'last') {
  const n = players.length;
  const delta = players.map(() => 0);
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      // i finished ahead of j; under "first out loses" only last place loses
      const s = until === 'first' && j < n - 1 ? 0.5 : 1;
      const e = 1 / (1 + 10 ** ((players[j].rating - players[i].rating) / 400));
      const k = (p) => (p.games < PROVISIONAL ? 20 : 12);
      delta[i] += k(players[i]) * (s - e);
      delta[j] += k(players[j]) * ((1 - s) - (1 - e));
    }
  }
  return players.map((p, i) => (p.bot ? 0 : Math.round(delta[i] * 10) / 10));
}

