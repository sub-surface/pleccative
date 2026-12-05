// Ratings for three-player Hackenbush: one global Durable Object with a SQLite table.
//
// Identity without accounts: the browser keeps a random secret key; the room hashes it (SHA-256, first 16 hex)
// into a public player id, so the key itself is never shown to anyone. Losing the key loses the rating; the
// page lets you copy it to another browser.
//
// The model: a game with three players is three two-player games, one per pair, decided by who finished ahead
// (under "first out loses" the two who survive draw). Each pair moves Elo ratings by K·(S − E) with
// E = 1 / (1 + 10^((Rb − Ra)/400)); K is 20 per pair for a player's first 12 rated games, then 12. Bots have
// fixed ratings and are never changed, so a game against bots is rated for the human only.
import { DurableObject } from 'cloudflare:workers';

import { START, BOT_RATING, rate, playerId } from '../src/scripts/hb-rating.js';

export { BOT_RATING, playerId };

export class HackenRatings extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    ctx.storage.sql.exec(`CREATE TABLE IF NOT EXISTS players (
      id TEXT PRIMARY KEY, name TEXT NOT NULL, rating REAL NOT NULL, games INTEGER NOT NULL,
      wins INTEGER NOT NULL, updated_at INTEGER NOT NULL)`);
    ctx.storage.sql.exec('CREATE INDEX IF NOT EXISTS by_rating ON players (rating DESC)');
  }

  row(id) {
    return this.ctx.storage.sql.exec('SELECT id, name, rating, games, wins FROM players WHERE id = ?', id).toArray()[0] || null;
  }

  get(ids) {
    return Object.fromEntries((ids || []).filter(Boolean).slice(0, 3).map((id) => {
      const r = this.row(id);
      return [id, r ? { rating: Math.round(r.rating), games: r.games } : { rating: START, games: 0 }];
    }));
  }

  /** One finished game: `order` is the finishing order, each { id, name } or { bot }. Returns rating changes. */
  record(order, until) {
    const players = order.map((p) => {
      if (p.bot) return { bot: p.bot, rating: BOT_RATING[p.bot] ?? START, games: 99 };
      const r = this.row(p.id);
      return { id: p.id, name: p.name, rating: r ? r.rating : START, games: r ? r.games : 0, wins: r ? r.wins : 0 };
    });
    const d = rate(players, until);
    const now = Date.now();
    const out = [];
    players.forEach((p, i) => {
      if (p.bot) { out.push({ bot: p.bot, rating: p.rating, delta: 0 }); return; }
      const rating = Math.max(100, p.rating + d[i]);
      const win = i === 0 && until !== 'first' ? 1 : 0;
      this.ctx.storage.sql.exec(
        `INSERT INTO players (id, name, rating, games, wins, updated_at) VALUES (?, ?, ?, 1, ?, ?)
         ON CONFLICT(id) DO UPDATE SET name = excluded.name, rating = excluded.rating, games = players.games + 1,
           wins = players.wins + excluded.wins, updated_at = excluded.updated_at`,
        p.id, p.name, rating, win, now,
      );
      out.push({ id: p.id, rating: Math.round(rating), delta: Math.round(rating - p.rating) });
    });
    return out;
  }

  /** The board: players with at least one game in the last 60 days, best first; plus where `id` stands. */
  top(n = 30, id = null) {
    const since = Date.now() - 60 * 86400e3;
    const list = this.ctx.storage.sql.exec(
      'SELECT id, name, rating, games, wins FROM players WHERE updated_at > ? ORDER BY rating DESC LIMIT ?', since, Math.min(100, n),
    ).toArray().map((r, i) => ({ rank: i + 1, name: r.name, rating: Math.round(r.rating), games: r.games, wins: r.wins, me: r.id === id }));
    let me = null;
    if (id) {
      const r = this.row(id);
      if (r) {
        const rank = this.ctx.storage.sql.exec('SELECT COUNT(*) AS n FROM players WHERE rating > ? AND updated_at > ?', r.rating, since).toArray()[0].n + 1;
        me = { rank, name: r.name, rating: Math.round(r.rating), games: r.games, wins: r.wins };
      } else me = { rank: null, rating: START, games: 0, wins: 0 };
    }
    return { players: list, me };
  }
}
