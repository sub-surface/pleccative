// Ratings for three-player Hackenbush: one global Durable Object with SQLite tables.
//
// Identity without accounts: the browser keeps a random secret key; the room hashes it (SHA-256, first 16 hex)
// into a public player id, so the key itself is never shown to anyone. Losing the key loses the rating; the
// page lets you copy it to another browser.
//
// The model: a game with three players is three two-player games, one per pair, decided by who finished ahead
// (under "first out loses" the two who survive draw). Each pair moves Elo ratings by K·(S − E) with
// E = 1 / (1 + 10^((Rb − Ra)/400)); K is 20 per pair for a player's first 12 rated games, then 12. Bots have
// fixed ratings and are never changed, so a game against bots is rated for the human only.
//
// Every rated game is logged (players, finishing order, changes, length, a hash of each player's network) so the
// admin page (worker/hb-admin.js) can look for farming. Hidden players keep playing but leave the public list.
import { DurableObject } from 'cloudflare:workers';
import { START, BOT_RATING, rate, playerId } from '../src/scripts/hb-rating.js';

export { BOT_RATING, playerId };

const DAY = 86400e3;
const LOGIN_WINDOW = 15 * 60e3, LOGIN_PER_NET = 5, LOGIN_GLOBAL_HOUR = 40;

export class HackenRatings extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    const sql = ctx.storage.sql;
    sql.exec(`CREATE TABLE IF NOT EXISTS players (
      id TEXT PRIMARY KEY, name TEXT NOT NULL, rating REAL NOT NULL, games INTEGER NOT NULL,
      wins INTEGER NOT NULL, updated_at INTEGER NOT NULL)`);
    for (const col of ['hidden INTEGER NOT NULL DEFAULT 0', 'created_at INTEGER NOT NULL DEFAULT 0', 'peak REAL NOT NULL DEFAULT 0']) {
      try { sql.exec(`ALTER TABLE players ADD COLUMN ${col}`); } catch { /* already there */ }
    }
    sql.exec('CREATE INDEX IF NOT EXISTS by_rating ON players (rating DESC)');
    sql.exec(`CREATE TABLE IF NOT EXISTS games (
      n INTEGER PRIMARY KEY AUTOINCREMENT, at INTEGER NOT NULL, room TEXT, until TEXT NOT NULL,
      plies INTEGER, ms INTEGER, reason TEXT, players TEXT NOT NULL)`);
    sql.exec('CREATE INDEX IF NOT EXISTS games_at ON games (at)');
    sql.exec('CREATE TABLE IF NOT EXISTS sightings (id TEXT NOT NULL, net TEXT NOT NULL, at INTEGER NOT NULL, PRIMARY KEY (id, net))');
    sql.exec('CREATE TABLE IF NOT EXISTS logins (at INTEGER NOT NULL, net TEXT NOT NULL, ok INTEGER NOT NULL)');
    sql.exec('CREATE TABLE IF NOT EXISTS admin_nets (net TEXT PRIMARY KEY, at INTEGER NOT NULL)');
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

  /**
   * One finished game. `order` is the finishing order, each { id, name, net } or { bot }; `meta` is
   * { room, plies, ms, reason }. Returns the rating changes, in the same order.
   */
  record(order, until, meta = {}) {
    const sql = this.ctx.storage.sql;
    const players = order.map((p) => {
      if (p.bot) return { bot: p.bot, rating: BOT_RATING[p.bot] ?? START, games: 99 };
      const r = this.row(p.id);
      return { id: p.id, name: p.name, net: p.net || null, rating: r ? r.rating : START, games: r ? r.games : 0 };
    });
    const d = rate(players, until);
    const now = Date.now();
    const out = [];
    players.forEach((p, i) => {
      if (p.bot) { out.push({ bot: p.bot, rating: p.rating, delta: 0 }); return; }
      const rating = Math.max(100, p.rating + d[i]);
      const win = i === 0 && until !== 'first' ? 1 : 0;
      sql.exec(
        `INSERT INTO players (id, name, rating, games, wins, updated_at, created_at, peak) VALUES (?, ?, ?, 1, ?, ?, ?, ?)
         ON CONFLICT(id) DO UPDATE SET name = excluded.name, rating = excluded.rating, games = players.games + 1,
           wins = players.wins + excluded.wins, updated_at = excluded.updated_at, peak = MAX(players.peak, excluded.rating)`,
        p.id, p.name, rating, win, now, now, rating,
      );
      if (p.net) sql.exec('INSERT INTO sightings (id, net, at) VALUES (?, ?, ?) ON CONFLICT(id, net) DO UPDATE SET at = excluded.at', p.id, p.net, now);
      out.push({ id: p.id, rating: Math.round(rating), delta: Math.round(rating - p.rating) });
    });
    const log = players.map((p, i) => (p.bot ? { bot: p.bot } : { id: p.id, name: p.name, net: p.net, before: Math.round(p.rating), delta: out[i].delta }));
    sql.exec('INSERT INTO games (at, room, until, plies, ms, reason, players) VALUES (?, ?, ?, ?, ?, ?, ?)',
      now, meta.room || null, until, meta.plies ?? null, meta.ms ?? null, meta.reason || null, JSON.stringify(log));
    sql.exec('DELETE FROM games WHERE at < ?', now - 120 * DAY);
    return out;
  }

  /** The public board: players with a game in the last 60 days, best first, not hidden; and where `id` stands. */
  top(n = 30, id = null) {
    const since = Date.now() - 60 * DAY;
    const list = this.ctx.storage.sql.exec(
      'SELECT id, name, rating, games, wins FROM players WHERE updated_at > ? AND hidden = 0 ORDER BY rating DESC LIMIT ?', since, Math.min(100, n),
    ).toArray().map((r, i) => ({ rank: i + 1, name: r.name, rating: Math.round(r.rating), games: r.games, wins: r.wins, me: r.id === id }));
    let me = null;
    if (id) {
      const r = this.row(id);
      if (r) {
        const rank = this.ctx.storage.sql.exec('SELECT COUNT(*) AS n FROM players WHERE rating > ? AND updated_at > ? AND hidden = 0', r.rating, since).toArray()[0].n + 1;
        me = { rank, name: r.name, rating: Math.round(r.rating), games: r.games, wins: r.wins };
      } else me = { rank: null, rating: START, games: 0, wins: 0 };
    }
    return { players: list, me };
  }

  // ---------------------------------------------------------------- admin (only reachable through hb-admin.js)

  /**
   * Login throttle. An attempt is reserved, counted as a failure, before the password is checked, so parallel
   * guesses cannot slip past the limit (this object handles one call at a time). A network the admin has signed
   * in from before is held only to its own limit; others are also held to a global limit, so a spread-out
   * attack can slow down new networks but cannot lock the admin out of a known one.
   * Returns a ticket for loginResult, or null when the network must wait.
   */
  loginBegin(net) {
    const sql = this.ctx.storage.sql;
    const now = Date.now();
    sql.exec('DELETE FROM logins WHERE at < ?', now - 3600e3);
    const mine = sql.exec('SELECT COUNT(*) AS n FROM logins WHERE net = ? AND ok = 0 AND at > ?', net, now - LOGIN_WINDOW).toArray()[0].n;
    const known = sql.exec('SELECT 1 FROM admin_nets WHERE net = ?', net).toArray().length > 0;
    const all = known ? 0 : sql.exec('SELECT COUNT(*) AS n FROM logins WHERE ok = 0').toArray()[0].n;
    if (mine >= LOGIN_PER_NET || all >= LOGIN_GLOBAL_HOUR) return null;
    return sql.exec('INSERT INTO logins (at, net, ok) VALUES (?, ?, 0) RETURNING rowid AS id', now, net).toArray()[0].id;
  }

  loginResult(ticket, net, ok) {
    if (!ok) return;
    const sql = this.ctx.storage.sql;
    sql.exec('UPDATE logins SET ok = 1 WHERE rowid = ?', ticket);
    sql.exec('DELETE FROM logins WHERE net = ? AND ok = 0', net);
    sql.exec('INSERT INTO admin_nets (net, at) VALUES (?, ?) ON CONFLICT(net) DO UPDATE SET at = excluded.at', net, Date.now());
  }

  adminAction(op, id) {
    const sql = this.ctx.storage.sql;
    if (!this.row(id)) return { ok: false, error: 'no such player' };
    if (op === 'hide') sql.exec('UPDATE players SET hidden = 1 WHERE id = ?', id);
    else if (op === 'unhide') sql.exec('UPDATE players SET hidden = 0 WHERE id = ?', id);
    else if (op === 'reset') sql.exec('UPDATE players SET rating = ?, games = 0, wins = 0, peak = ? WHERE id = ?', START, START, id);
    else return { ok: false, error: 'unknown action' };
    return { ok: true };
  }

  /** Everything the admin page shows, with the suspicious patterns worked out here. */
  adminData() {
    const sql = this.ctx.storage.sql;
    const now = Date.now();
    const players = sql.exec('SELECT id, name, rating, games, wins, updated_at, created_at, peak, hidden FROM players ORDER BY rating DESC LIMIT 500').toArray();
    const games = sql.exec('SELECT n, at, room, until, plies, ms, reason, players FROM games WHERE at > ? ORDER BY at DESC LIMIT 2000', now - 30 * DAY).toArray()
      .map((g) => ({ ...g, players: JSON.parse(g.players) }));
    const nets = sql.exec('SELECT id, net FROM sightings').toArray();
    const byId = new Map(players.map((p) => [p.id, p]));
    const nameOf = (id) => byId.get(id)?.name || id.slice(0, 6);
    const flags = [];
    const flag = (kind, level, text, ids, game = null) => flags.push({ kind, level, text, ids, game });

    // 1. people sharing a network in one rated game (three tabs, or a household)
    const shared = new Map();
    for (const g of games) {
      const seen = new Map();
      for (const p of g.players.filter((x) => !x.bot && x.net)) {
        if (seen.has(p.net)) { const key = [seen.get(p.net), p.id].sort().join('|'); shared.set(key, (shared.get(key) || 0) + 1); } else seen.set(p.net, p.id);
      }
    }
    for (const [key, n] of shared) {
      const [a, b] = key.split('|');
      flag('same-network', 2, `${nameOf(a)} and ${nameOf(b)} shared a network in ${n} rated game${n === 1 ? '' : 's'}`, [a, b]);
    }
    // 2. one network, many player keys
    const keysPerNet = new Map();
    for (const { id, net } of nets) { if (!keysPerNet.has(net)) keysPerNet.set(net, new Set()); keysPerNet.get(net).add(id); }
    for (const [, ids] of keysPerNet) if (ids.size >= 3) flag('many-keys', ids.size >= 5 ? 2 : 1, `${ids.size} player keys from one network: ${[...ids].map(nameOf).join(', ')}`, [...ids]);
    // 3. the same pair again and again, with the same one always ahead
    const pairs = new Map();
    for (const g of games) {
      if (now - g.at > 7 * DAY) continue;
      const ids = g.players.map((p) => p.id || null);
      for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) {
        if (!ids[i] || !ids[j]) continue;
        const key = [ids[i], ids[j]].sort().join('|');
        const r = pairs.get(key) || { n: 0, ahead: {} };
        r.n++; r.ahead[ids[i]] = (r.ahead[ids[i]] || 0) + 1;
        pairs.set(key, r);
      }
    }
    for (const [key, r] of pairs) {
      const [a, b] = key.split('|');
      const top = Math.max(r.ahead[a] || 0, r.ahead[b] || 0);
      if (r.n >= 5 && top / r.n >= 0.85) {
        const winner = (r.ahead[a] || 0) >= (r.ahead[b] || 0) ? a : b;
        flag('one-sided-pair', r.n >= 10 ? 2 : 1, `${nameOf(winner)} finished ahead of ${nameOf(winner === a ? b : a)} in ${top} of ${r.n} games this week`, [a, b]);
      }
    }
    // 4. very short rated games between people (someone throwing games)
    const quick = new Map();
    for (const g of games) {
      const people = g.players.filter((p) => !p.bot);
      if (people.length < 2 || !(g.ms < 20e3 || g.plies < 5 || g.reason === 'resign')) continue;
      for (const p of people) quick.set(p.id, (quick.get(p.id) || 0) + 1);
    }
    for (const [id, n] of quick) if (n >= 3) flag('quick-games', n >= 6 ? 2 : 1, `${nameOf(id)} was in ${n} very short or resigned rated games against people`, [id]);
    // 5. fast climbers
    const gain = new Map();
    for (const g of games) if (now - g.at < DAY) for (const p of g.players) if (p.id) gain.set(p.id, (gain.get(p.id) || 0) + p.delta);
    for (const [id, x] of gain) if (x >= 150) flag('climber', x >= 300 ? 2 : 1, `${nameOf(id)} gained ${x} points in 24 hours`, [id]);

    const flagged = new Map();
    for (const f of flags) for (const id of f.ids) flagged.set(id, Math.max(flagged.get(id) || 0, f.level));
    const netsOf = new Map();
    for (const { id, net } of nets) netsOf.set(id, (netsOf.get(id) || 0) + 1);
    const count = (ms) => games.filter((g) => now - g.at < ms).length;
    return {
      now,
      summary: { players: players.length, games24h: count(DAY), games7d: count(7 * DAY), games30d: games.length, hidden: players.filter((p) => p.hidden).length,
        failedLogins: sql.exec('SELECT COUNT(*) AS n FROM logins WHERE ok = 0').toArray()[0].n },
      flags: flags.sort((a, b) => b.level - a.level).slice(0, 200),
      players: players.map((p) => ({ ...p, rating: Math.round(p.rating), peak: Math.round(Math.max(p.peak, p.rating)), nets: netsOf.get(p.id) || 0, flag: flagged.get(p.id) || 0 })),
      games: games.slice(0, 300).map((g) => ({ ...g, players: g.players.map((p) => (p.bot ? p : { ...p, name: p.name, net: p.net ? p.net.slice(0, 6) : null })) })),
    };
  }
}
