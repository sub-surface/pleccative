// Three-player Hackenbush rooms: one HackenRoom Durable Object per room (authoritative), one HackenLobby DO
// that indexes the open ones. The shape follows janken (rps-chess/src/worker.js): server-minted seat tokens,
// hibernatable WebSockets carrying their identity in attachments, per-socket rate limits, one alarm for every
// deadline, and a full in-memory reset on expiry, because a DO instance outlives the room it hosted.
//
// Fairness, in order of importance:
//   1. the position is symmetric under a third of a turn (hb.generate), so the picture favours no colour;
//   2. a match plays that one position three times and rotates colours, so each player moves first, second and
//      third once (moving first is a real handicap: in a symmetric position the other two can copy the first
//      player's cuts round the tripod and force them out);
//   3. colours are dealt by the server's random permutation; the generator prefers open positions, where any
//      of the three could go out first and nobody is safe from a coalition;
//   4. clocks, and a forfeit for anyone gone too long, so nobody can hold the other two hostage;
//   5. while a game is live the shared analysis board is locked, and only the three players can chat;
//   6. bots, for a seat nobody fills, play by the same rules and the same clock, through the same code path.
import { DurableObject } from 'cloudflare:workers';
import * as H from '../src/scripts/hb.js';
import { fairPosition, botMove } from '../src/scripts/hb-solve.js';
import { playerId, BOT_RATING } from './hb-ratings.js';

const ROOM_TTL_MS = 45 * 60 * 1000;
const SEAT_GRACE_MS = 90 * 1000;          // between games, a seat empty this long is freed
const ABANDON_MS = 90 * 1000;             // during a game, gone this long forfeits
const MAX_GUESTS = 24;
const MAX_MESSAGES_PER_SECOND = 30;
const CHAT_WINDOW_MS = 5000;
const MAX_CHAT_PER_WINDOW = 8;
const LOBBY_LIMIT = 60;
const MAX_MESSAGE = 16384;                  // a pasted game record can be a few kilobytes
const BOT_DELAY_MS = [650, 1300];           // bots think for a moment, so a human can follow
const BOT_BUDGET = 300000;
export const BOT_LEVELS = { easy: 'Bot (easy)', strong: 'Bot (strong)' };

export const CLOCKS = { none: null, '1+2': [60e3, 2e3], '3+2': [180e3, 2e3], '5+5': [300e3, 5e3], '10+2': [600e3, 2e3], '15+10': [900e3, 10e3] };
export const DEFAULTS = { size: 5, clock: '10+2', games: 3, shape: 'bush', mix: 'tangled', neutral: 0, until: 'last' };

const cleanName = (v) => (v || '').toString().replace(/[^\w \-]/g, '').trim().slice(0, 20) || 'guest';
const cleanToken = (v) => (v || '').toString().replace(/[^a-z0-9]/gi, '').slice(0, 32);
export const cleanRoom = (v) => (v || '').toString().replace(/[^a-z0-9_-]/gi, '').slice(0, 40);
const cleanChat = (v) => (v || '').toString().replace(/[\u0000-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, 240);

export function cleanSettings(raw = {}) {
  const size = Number.isInteger(raw.size) ? Math.max(3, Math.min(10, raw.size)) : DEFAULTS.size;
  const clock = Object.hasOwn(CLOCKS, raw.clock) ? raw.clock : DEFAULTS.clock;
  const games = raw.games === 1 ? 1 : 3;
  // the old third shape, 'tangle', is bushes with tangled colours
  const { shape, mix } = H.shapeOpts({ shape: raw.shape, mix: raw.mix });
  const neutral = Number.isInteger(raw.neutral) ? Math.max(0, Math.min(2, raw.neutral)) : DEFAULTS.neutral;
  const until = raw.until === 'first' ? 'first' : 'last';
  const code = typeof raw.code === 'string' && H.decode(raw.code) ? H.encode(H.decode(raw.code)) : null;
  return { size, clock, games, shape, mix, neutral, until, code };
}

const genOpts = (s) => ({ shape: s.shape, mix: s.mix, neutral: s.neutral });

async function netId(ip) {
  if (!ip) return null;
  const d = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(`hb-net:${ip}`));
  return [...new Uint8Array(d)].slice(0, 8).map((b) => b.toString(16).padStart(2, '0')).join('');
}

const randomU32 = () => crypto.getRandomValues(new Uint32Array(1))[0];
function randomPerm() {
  const p = [0, 1, 2];
  for (let i = 2; i > 0; i--) { const j = randomU32() % (i + 1); [p[i], p[j]] = [p[j], p[i]]; }
  return p;
}
const logError = (event, error, data = {}) => console.error(JSON.stringify({
  level: 'error', event, message: error instanceof Error ? error.message : String(error), ...data,
}));

export class HackenRoom extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.resetRoom();
    // Heartbeat without waking the object: clients send "ping" and the runtime answers "pong" by itself.
    try { ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair('ping', 'pong')); } catch { /* older runtime */ }
    ctx.blockConcurrencyWhile(async () => {
      const saved = await ctx.storage.get('room');
      if (!saved) return;
      Object.assign(this, saved);
      this.rebuild();
    });
  }

  // Every per-room field, in one place: expiry must clear all of them (see the header).
  resetRoom() {
    this.kind = null;
    this.room = null;
    this.unlisted = false;
    this.settings = { ...DEFAULTS, code: null };
    this.seats = [null, null, null];          // { token, name, discAt } or a bot: { bot: 'easy' | 'strong', name }
    this.ready = [false, false, false];
    this.match = null;                         // { seed, code, open, perm, gameNo, scores, games: [] }
    this.game = null;                          // { actions, clock, turnAt, status, endReason, ranking }
    this.analysis = { code: null, actions: [], cursor: 0, by: null, rev: 0, until: 'last' };
    this.expiresAt = 0;
    this.listedKey = null;
    this.st = null;                            // derived: replay of the live game
  }

  persisted() {
    const { kind, room, unlisted, settings, seats, ready, match, game, analysis, expiresAt, listedKey } = this;
    return { kind, room, unlisted, settings, seats, ready, match, game, analysis, expiresAt, listedKey };
  }

  async persist() { await this.ctx.storage.put('room', this.persisted()); }

  rebuild() {
    this.st = this.game && this.match ? H.replay(H.decode(this.match.code), this.game.actions, false, this.match.until) : null;
  }

  colourOf(seat) {
    if (!this.match) return null;
    return H.COLOURS[(this.match.perm[seat] + this.match.gameNo) % 3];
  }

  seatOf(colour) {
    return [0, 1, 2].find((s) => this.colourOf(s) === colour);
  }

  live() { return !!(this.game && this.game.status === 'live'); }

  sockets() { return this.ctx.getWebSockets().filter((s) => s.readyState === 1); }

  seatOnline(seat, excluding = null) {
    if (this.seats[seat]?.bot) return true;
    const token = this.seats[seat]?.token;
    return !!token && this.sockets().some((s) => s !== excluding && (s.deserializeAttachment() || {}).token === token);
  }

  // ---------------------------------------------------------------- connect
  async fetch(request) {
    const url = new URL(request.url);
    if (request.headers.get('Upgrade')?.toLowerCase() !== 'websocket') return new Response('expected websocket', { status: 426 });
    const now = Date.now();
    if (!this.kind) {
      this.kind = url.searchParams.get('kind') === 'analysis' ? 'analysis' : 'game';
      this.room = cleanRoom(url.searchParams.get('room'));
      this.unlisted = url.searchParams.get('unlisted') === '1';
      try { this.settings = cleanSettings(JSON.parse(url.searchParams.get('settings') || '{}')); } catch { /* defaults */ }
      const code = this.settings.code || H.encode(fairPosition(randomU32(), this.settings.size, genOpts(this.settings)).pos);
      this.analysis = { code, actions: [], cursor: 0, by: null, rev: 1, until: this.settings.until };
      // "play against bots": the creator asks for bots in the other two seats
      const bots = url.searchParams.get('bots');
      if (this.kind === 'game' && Object.hasOwn(BOT_LEVELS, bots)) {
        this.seats[1] = { bot: bots, name: BOT_LEVELS[bots] };
        this.seats[2] = { bot: bots, name: BOT_LEVELS[bots] };
        this.ready = [false, true, true];
      }
    }
    this.releaseSeats(now);

    const claimed = cleanToken(url.searchParams.get('token'));
    const name = cleanName(url.searchParams.get('name'));
    const uid = await playerId(url.searchParams.get('pid'));
    const net = await netId(request.headers.get('CF-Connecting-IP'));
    let role = this.kind === 'analysis' ? 'A' : 'S', token = null;
    if (this.kind === 'game') {
      const mine = this.seats.findIndex((s) => s && !s.bot && claimed && s.token === claimed);
      const free = url.searchParams.get('watch') === '1' ? -1 : this.seats.findIndex((s) => !s);
      // Only a token that already holds a seat is honoured; a new seat always gets a server-minted one.
      if (mine >= 0) { role = String(mine); token = claimed; this.seats[mine].discAt = null; this.seats[mine].name = name; }
      else if (free >= 0 && !this.live()) {
        role = String(free);
        token = crypto.randomUUID().replace(/-/g, '');
        this.seats[free] = { token, name, discAt: null, uid, net };
        this.ready[free] = false;
      }
    }
    if (!/^[012]$/.test(role) && this.sockets().filter((s) => !/^[012]$/.test((s.deserializeAttachment() || {}).role)).length >= MAX_GUESTS) {
      return new Response('room is full', { status: 503 });
    }
    this.touch(now);
    const { 0: client, 1: server } = new WebSocketPair();
    this.ctx.acceptWebSocket(server);
    const id = crypto.randomUUID().slice(0, 8);
    server.serializeAttachment({ role, token, name, id, uid, net, rateAt: now, rateCount: 0 });
    if (/^[012]$/.test(role)) await this.loadRatings();
    if (token) {
      // A reconnect fences an older tab holding the same seat.
      for (const s of this.sockets()) {
        if (s !== server && (s.deserializeAttachment() || {}).token === token) {
          // say why first: a close frame can take a while to surface in some clients
          try { s.send(JSON.stringify({ type: 'fenced' })); s.close(4000, 'reconnected elsewhere'); } catch { /* closed */ }
        }
      }
    }
    await this.persist();
    await this.scheduleAlarm(now);
    await this.syncLobby();
    server.send(JSON.stringify({ type: 'welcome', role, token, id, state: this.stateMsg() }));
    this.broadcast(server);
    return new Response(null, { status: 101, webSocket: client });
  }

  // ---------------------------------------------------------------- messages
  async webSocketMessage(socket, raw) {
    if (typeof raw !== 'string' || raw.length > MAX_MESSAGE) return;
    let m;
    try { m = JSON.parse(raw); } catch { return; }
    const at = socket.deserializeAttachment() || {};
    const now = Date.now();
    if (!at.rateAt || now - at.rateAt >= 1000) { at.rateAt = now; at.rateCount = 1; } else at.rateCount++;
    socket.serializeAttachment(at);
    if (at.rateCount > MAX_MESSAGES_PER_SECOND) { try { socket.close(1008, 'message rate exceeded'); } catch { /* closed */ } return; }
    if (!this.kind) { try { socket.send(JSON.stringify({ type: 'expired' })); socket.close(4002, 'room expired'); } catch { /* closed */ } return; }
    const seat = /^[012]$/.test(at.role) ? Number(at.role) : -1;
    if (seat >= 0 && this.seats[seat]?.token !== at.token) { try { socket.close(4001, 'seat replaced'); } catch { /* closed */ } return; }

    const handler = this.handlers[m.type];
    if (!handler) return;
    try {
      const changed = await handler.call(this, socket, at, seat, m, now);
      if (changed) {
        this.touch(now);
        await this.persist();
        await this.scheduleAlarm(now);
        await this.syncLobby();
        this.broadcast();
      }
    } catch (error) {
      logError('hb_message_failed', error, { room: this.room, type: m.type });
      this.sendError(socket, 'something went wrong');
    }
  }

  get handlers() {
    return {
      sync(socket) { socket.send(JSON.stringify({ type: 'state', state: this.stateMsg() })); return false; },

      name(socket, at, seat, m) {
        at.name = cleanName(m.name);
        socket.serializeAttachment(at);
        if (seat >= 0) this.seats[seat].name = at.name;
        return true;
      },

      settings(socket, at, seat, m) {
        if (seat !== this.hostSeat()) return this.sendError(socket, 'only the host changes settings');
        if (this.live()) return this.sendError(socket, 'finish this game first');
        this.settings = cleanSettings({ ...this.settings, ...m.settings });
        this.match = null;
        this.game = null;
        this.resetReady();
        return true;
      },

      async ready(socket, at, seat, m, now) {
        if (seat < 0 || this.live()) return false;
        this.ready[seat] = !!m.on;
        this.maybeStart(now);
        return true;
      },

      async cut(socket, at, seat, m, now) {
        if (seat < 0 || !this.live()) return this.sendError(socket, 'no game in progress');
        if (m.ply !== this.game.actions.length) return this.sendError(socket, 'out of date');
        if (this.colourOf(seat) !== this.st.turn) return this.sendError(socket, 'not your turn');
        if (this.flagIfDue(now)) return true;
        if (!H.canCut(this.st, m.e)) return this.sendError(socket, 'illegal cut');
        this.applyCut(m.e, now);
        return true;
      },

      // A watcher takes a free seat between games; the server mints the seat token.
      sit(socket, at, seat, m) {
        if (this.kind !== 'game' || seat >= 0) return false;
        if (this.live()) return this.sendError(socket, 'wait for this game to end');
        const s = Number.isInteger(m.seat) && !this.seats[m.seat] ? m.seat : this.seats.findIndex((x) => !x);
        if (s < 0 || s > 2 || this.seats[s]) return this.sendError(socket, 'no free seat');
        const token = crypto.randomUUID().replace(/-/g, '');
        this.seats[s] = { token, name: at.name, discAt: null, uid: at.uid || null, net: at.net || null };
        void this.loadRatings().then(() => this.broadcast());
        at.role = String(s); at.token = token;
        socket.serializeAttachment(at);
        this.match = null; this.game = null;
        this.resetReady();
        socket.send(JSON.stringify({ type: 'seat', role: at.role, token }));
        return true;
      },

      stand(socket, at, seat) {
        if (seat < 0) return false;
        if (this.live()) return this.sendError(socket, 'resign first');
        this.seats[seat] = null;
        at.role = 'S'; at.token = null;
        socket.serializeAttachment(at);
        this.match = null; this.game = null;
        this.resetReady();
        socket.send(JSON.stringify({ type: 'seat', role: 'S', token: null }));
        return true;
      },

      // The host fills an empty seat with a bot, or frees a bot's seat (level null).
      bot(socket, at, seat, m, now) {
        if (seat !== this.hostSeat()) return this.sendError(socket, 'only the host adds bots');
        if (this.live()) return this.sendError(socket, 'finish this game first');
        const s = m.seat;
        if (!Number.isInteger(s) || s < 0 || s > 2) return false;
        if (m.level === null) { if (!this.seats[s]?.bot) return false; this.seats[s] = null; }
        else {
          if (this.seats[s] || !Object.hasOwn(BOT_LEVELS, m.level)) return this.sendError(socket, 'that seat is taken');
          this.seats[s] = { bot: m.level, name: BOT_LEVELS[m.level] };
        }
        this.match = null; this.game = null;
        this.resetReady();
        this.maybeStart(now);
        return true;
      },

      async resign(socket, at, seat, m, now) {
        if (seat < 0 || !this.live()) return false;
        this.forfeit(this.colourOf(seat), 'resign', now);
        return true;
      },

      chat(socket, at, seat, m, now) {
        if (this.live() && seat < 0) return this.sendError(socket, 'only the players can chat during a game');
        if (!at.chatAt || now - at.chatAt >= CHAT_WINDOW_MS) { at.chatAt = now; at.chatCount = 1; } else at.chatCount++;
        socket.serializeAttachment(at);
        if (at.chatCount > MAX_CHAT_PER_WINDOW) return this.sendError(socket, 'chat rate exceeded');
        const text = cleanChat(m.text);
        if (!text) return false;
        const colour = seat >= 0 && this.match ? this.colourOf(seat) : null;
        this.send({ type: 'chat', name: at.name, colour, role: at.role, text, ts: now });
        return false;
      },

      // Pointing at an edge is ephemeral: relayed, never stored.
      hover(socket, at, seat, m) {
        if (this.live()) return false;
        const e = Number.isInteger(m.e) && m.e >= 0 && m.e < H.MAX_EDGES ? m.e : null;
        this.send({ type: 'hover', id: at.id, name: at.name, e }, socket);
        return false;
      },

      an(socket, at, seat, m) {
        if (this.live()) return this.sendError(socket, 'the board is locked while a game is live');
        const A = this.analysis;
        const pos = H.decode(A.code);
        const until = A.until || 'last';
        if (m.op === 'goto') {
          A.cursor = Math.max(0, Math.min(A.actions.length, m.ply | 0));
        } else if (m.op === 'act') {
          if (m.ply !== A.cursor || !H.isAction(m.a) || (typeof m.a === 'string' && m.a !== 'p')) return this.sendError(socket, 'out of date');
          const st = H.replay(pos, A.actions.slice(0, A.cursor), true, until);
          if (H.apply(st, m.a, true) === null) return this.sendError(socket, 'illegal here');
          // Cutting from an earlier ply starts a new line: the old continuation is dropped (keep it with "copy").
          A.actions = [...A.actions.slice(0, A.cursor), m.a];
          A.cursor++;
        } else if (m.op === 'load') {
          let rec;
          try { rec = H.fromRecord({ position: m.code, moves: m.actions || [], rules: { until: m.until || until }, cursor: m.cursor }); }
          catch (e) { return this.sendError(socket, e.message); }
          Object.assign(A, { code: rec.code, actions: rec.actions, cursor: rec.cursor, until: rec.until });
        } else if (m.op === 'new') {
          const opts = { ...this.settings, ...(m.opts && typeof m.opts === 'object' ? m.opts : {}) };
          const s2 = cleanSettings({ size: Number.isInteger(m.size) ? m.size : opts.size, shape: opts.shape, mix: opts.mix, neutral: opts.neutral });
          Object.assign(A, { code: H.encode(fairPosition(randomU32(), s2.size, genOpts(s2)).pos), actions: [], cursor: 0 });
        } else if (m.op === 'rules') {
          const u = m.until === 'first' ? 'first' : 'last';
          try { H.replay(pos, A.actions, true, u); } catch { return this.sendError(socket, 'that line does not fit those rules'); }
          A.until = u;
        } else if (m.op === 'game') {
          const g = this.match?.games?.[m.index | 0];
          if (!g) return false;
          Object.assign(A, { code: this.match.code, actions: [...g.actions], cursor: g.actions.length, until: this.match.until });
        } else return false;
        A.by = at.name;
        A.rev++;
        return true;
      },
    };
  }

  /** The host is the first person (not bot) in a seat. */
  hostSeat() { return this.seats.findIndex((s) => s && !s.bot); }

  resetReady() { this.ready = this.seats.map((s) => !!s?.bot); }

  maybeStart(now) {
    if (this.kind === 'game' && !this.live() && this.seats.every(Boolean) && this.hostSeat() >= 0
      && this.seats.every((s, i) => s.bot || this.ready[i])) this.startGame(now);
  }

  /** A cut by whoever is to move (a person or a bot): clocks, record, end of game, next bot. */
  applyCut(e, now) {
    const mover = this.st.turn;
    H.cut(this.st, e);
    this.game.actions.push(e);
    if (this.game.clock) this.game.clock[mover] += CLOCKS[this.settings.clock][1] - (now - this.game.turnAt);
    this.game.turnAt = now;
    if (this.st.over) this.endGame('board', now);
    else this.planBot(now);
  }

  /** If a bot is to move, decide when it moves (the alarm does the rest). */
  planBot(now) {
    if (!this.live()) { if (this.game) this.game.botAt = null; return; }
    const seat = this.seatOf(this.st.turn);
    this.game.botAt = this.seats[seat]?.bot ? now + BOT_DELAY_MS[0] + Math.floor(Math.random() * (BOT_DELAY_MS[1] - BOT_DELAY_MS[0])) : null;
  }

  botTurn(now) {
    if (!this.live() || !this.game.botAt || now < this.game.botAt) return false;
    const seat = this.seatOf(this.st.turn);
    const bot = this.seats[seat]?.bot;
    if (!bot) { this.game.botAt = null; return false; }
    const e = botMove(this.st, bot, Math.random, { budget: BOT_BUDGET });
    if (e === null || !H.canCut(this.st, e)) { this.game.botAt = null; return false; }
    this.applyCut(e, now);
    return true;
  }

  // ---------------------------------------------------------------- games
  startGame(now) {
    if (!this.match || this.match.gameNo + 1 >= this.match.total) {
      const custom = this.settings.code;
      const fair = custom ? { pos: H.decode(custom), seed: null, open: null } : fairPosition(randomU32(), this.settings.size, genOpts(this.settings));
      this.match = {
        seed: fair.seed, code: H.encode(fair.pos), open: fair.open, symmetric: H.isSymmetric(fair.pos),
        perm: randomPerm(), gameNo: 0, total: this.settings.games, scores: [0, 0, 0], games: [], until: this.settings.until,
        rated: this.ratable(),
      };
    } else {
      this.match.gameNo++;
    }
    const clock = CLOCKS[this.settings.clock];
    this.game = {
      actions: [], status: 'live', startedAt: now, turnAt: now, endReason: null, ranking: null,
      clock: clock ? { R: clock[0], G: clock[0], B: clock[0] } : null, botAt: null,
    };
    this.resetReady();
    this.rebuild();
    this.planBot(now);
  }

  /** Charge the mover's clock up to now; if it has run out, they lose on time. */
  flagIfDue(now) {
    if (!this.live() || !this.game.clock) return false;
    const c = this.st.turn;
    if (this.game.clock[c] - (now - this.game.turnAt) > 0) return false;
    this.forfeit(c, 'time', now);
    return true;
  }

  forfeit(colour, reason, now) {
    if (!this.live() || this.st.out.includes(colour)) return;
    if (this.game.clock) {
      // whoever is to move has been thinking since turnAt: charge them before the clock restarts
      const mover = this.st.turn;
      this.game.clock[mover] = Math.max(0, this.game.clock[mover] - (now - this.game.turnAt));
      if (reason === 'time') this.game.clock[colour] = 0;
    }
    H.forfeit(this.st, colour);
    this.game.actions.push('x' + colour);
    this.game.turnAt = now;
    this.game.forfeits = { ...(this.game.forfeits || {}), [colour]: reason };
    if (this.st.over) this.endGame(reason, now);
    else this.planBot(now);
  }

  /**
   * Rated: a generated (fair) position, a clock, a three-game match, at least one person, and every person with a player id of
   * their own (two seats with the same id would be someone playing themselves).
   */
  ratable() {
    // a one-game match is casual: the seat you are dealt matters too much for it to count (research/SURREALS.md)
    if (this.settings.code || !CLOCKS[this.settings.clock] || this.settings.games !== 3) return false;
    const people = this.seats.filter((x) => x && !x.bot);
    const ids = people.map((x) => x.uid);
    // Farming with several tabs and keys is not blocked here: rated games are logged with a hash of each player's
    // network, and the admin page (worker/hb-admin.js) flags it.
    return people.length > 0 && ids.every(Boolean) && new Set(ids).size === ids.length;
  }

  ratings() { return this.env.HB_RATINGS.get(this.env.HB_RATINGS.idFromName('global')); }

  /** Fill in each seated person's rating, for the seat list. */
  async loadRatings() {
    const ids = this.seats.map((x) => (x && !x.bot ? x.uid : null)).filter(Boolean);
    if (!ids.length || !this.env.HB_RATINGS) return;
    try {
      const got = await this.ratings().get(ids);
      for (const seat of this.seats) if (seat?.uid && got[seat.uid]) { seat.rating = got[seat.uid].rating; seat.rgames = got[seat.uid].games; }
    } catch (e) { logError('hb_ratings_get_failed', e, { room: this.room }); }
  }

  /** After a rated game: record it, then show everyone the changes. */
  async rateGame(index, ranking, until) {
    const order = ranking.map((s) => (this.seats[s]?.bot ? { bot: this.seats[s].bot } : { id: this.seats[s]?.uid, name: this.seats[s]?.name || 'guest', net: this.seats[s]?.net || null }));
    const g = this.game;
    const meta = { room: this.room, plies: g?.actions?.length ?? null, ms: g?.endedAt && g?.startedAt ? g.endedAt - g.startedAt : null, reason: g?.endReason || null };
    if (order.some((p) => !p.bot && !p.id)) return;
    try {
      const res = await this.ratings().record(order, until, meta);
      const changes = {};
      ranking.forEach((s, i) => {
        changes[s] = res[i];
        if (this.seats[s] && !this.seats[s].bot) { this.seats[s].rating = res[i].rating; this.seats[s].rgames = (this.seats[s].rgames || 0) + 1; }
      });
      if (this.match?.games[index]) this.match.games[index].ratings = changes;
      await this.persist();
      this.broadcast();
    } catch (e) { logError('hb_rating_failed', e, { room: this.room }); }
  }

  endGame(reason, now) {
    const ranking = H.ranking(this.st).map((c) => this.seatOf(c));
    const pts = H.rulesOf(this.match.until).points;
    ranking.forEach((seat, place) => { this.match.scores[seat] += pts[place]; });
    this.game.botAt = null;
    this.game.status = 'over';
    this.game.endReason = reason;
    this.game.ranking = ranking;
    this.game.endedAt = now;
    const colours = Object.fromEntries([0, 1, 2].map((s) => [s, this.colourOf(s)]));
    this.match.games.push({ actions: [...this.game.actions], colours, ranking, forfeits: this.game.forfeits || null });
    if (this.match.rated && this.env.HB_RATINGS) void this.rateGame(this.match.games.length - 1, ranking, this.match.until);
    // The finished game becomes the shared analysis board straight away.
    Object.assign(this.analysis, { code: this.match.code, actions: [...this.game.actions], cursor: this.game.actions.length, by: null, until: this.match.until });
    this.analysis.rev++;
  }

  releaseSeats(now) {
    let changed = false;
    for (let s = 0; s < 3; s++) {
      const seat = this.seats[s];
      if (!seat || seat.bot || !seat.discAt || this.seatOnline(s)) continue;
      if (this.live() && now - seat.discAt >= ABANDON_MS) {
        this.forfeit(this.colourOf(s), 'abandon', now);
        changed = true;
      } else if (!this.live() && now - seat.discAt >= SEAT_GRACE_MS) {
        // A new face in the seat starts a new match: scores belong to the three who played them.
        this.seats[s] = null;
        this.match = null;
        this.game = null;
        this.resetReady();
        changed = true;
      }
    }
    return changed;
  }

  touch(now = Date.now()) { this.expiresAt = now + ROOM_TTL_MS; }

  async scheduleAlarm(now = Date.now()) {
    const d = [this.expiresAt || now + ROOM_TTL_MS];
    for (const seat of this.seats) if (seat?.discAt) d.push(seat.discAt + (this.live() ? ABANDON_MS : SEAT_GRACE_MS));
    if (this.live() && this.game.clock) d.push(this.game.turnAt + Math.max(0, this.game.clock[this.st.turn]));
    if (this.live() && this.game.botAt) d.push(this.game.botAt);
    await this.ctx.storage.setAlarm(Math.max(now + 1, Math.min(...d)));
  }

  async alarm() {
    const now = Date.now();
    if (this.expiresAt && now >= this.expiresAt) {
      try { await this.lobby().remove(this.room); } catch (e) { logError('hb_lobby_remove_failed', e, { room: this.room }); }
      for (const s of this.ctx.getWebSockets()) { try { s.send(JSON.stringify({ type: 'expired' })); s.close(4002, 'room expired'); } catch { /* closed */ } }
      await this.ctx.storage.deleteAll();
      this.resetRoom();
      return;
    }
    let changed = this.flagIfDue(now);
    changed = this.releaseSeats(now) || changed;
    try { changed = this.botTurn(now) || changed; } catch (e) { logError('hb_bot_failed', e, { room: this.room }); this.game.botAt = null; }
    if (changed) {
      await this.persist();
      await this.syncLobby();
      this.broadcast();
    }
    await this.scheduleAlarm(now);
  }

  async webSocketClose(socket) {
    const at = socket.deserializeAttachment() || {};
    const seat = /^[012]$/.test(at.role) ? Number(at.role) : -1;
    if (seat >= 0 && this.seats[seat]?.token === at.token && !this.seatOnline(seat, socket)) {
      this.seats[seat].discAt = Date.now();
      await this.persist();
      await this.scheduleAlarm();
      await this.syncLobby();
    }
    this.broadcast(socket);
  }

  webSocketError(socket) { try { socket.close(1011, 'connection error'); } catch { /* closed */ } }

  // ---------------------------------------------------------------- output
  sendError(socket, msg) { try { socket.send(JSON.stringify({ type: 'error', msg })); } catch { /* closed */ } return false; }

  send(payload, excluding = null) {
    const text = JSON.stringify(payload);
    for (const s of this.sockets()) if (s !== excluding) { try { s.send(text); } catch { /* closing */ } }
  }

  broadcast(excluding = null) { this.send({ type: 'state', state: this.stateMsg() }, excluding); }

  stateMsg() {
    const people = this.sockets().map((s) => {
      const at = s.deserializeAttachment() || {};
      return { id: at.id, name: at.name, role: at.role };
    });
    const phase = !this.match ? 'waiting' : this.live() ? 'live'
      : this.match.games.length >= this.match.total ? 'done' : 'between';
    return {
      kind: this.kind, room: this.room, unlisted: this.unlisted, settings: this.settings, phase, now: Date.now(),
      host: this.hostSeat(),
      seats: this.seats.map((s, i) => (s ? {
        name: s.name, bot: s.bot || null, online: this.seatOnline(i), ready: this.ready[i], colour: this.colourOf(i),
        rating: s.bot ? BOT_RATING[s.bot] : s.rating ?? null, provisional: !s.bot && (s.rgames ?? 0) < 12, rated: !!(s.bot || s.uid),
      } : null)),
      rated: this.match ? !!this.match.rated : this.ratable(),
      match: this.match && {
        code: this.match.code, seed: this.match.seed, open: this.match.open, symmetric: this.match.symmetric, until: this.match.until, rated: !!this.match.rated,
        gameNo: this.match.gameNo, total: this.match.total, scores: this.match.scores, games: this.match.games,
      },
      game: this.game,
      analysis: this.analysis,
      people,
    };
  }

  lobby() { return this.env.HB_LOBBY.get(this.env.HB_LOBBY.idFromName('global')); }

  // Listed: public game rooms with a free seat and no live game, and public analysis rooms with someone in.
  async syncLobby() {
    if (!this.room || !this.kind) return;
    const seated = this.seats.filter(Boolean).length;
    const bots = this.seats.filter((x) => x?.bot).length;
    const present = this.sockets().length;
    const open = !this.unlisted && present > 0
      && (this.kind === 'analysis' || (seated < 3 && !this.live()));
    const entry = open ? {
      room: this.room, kind: this.kind, host: this.seats.find((x) => x && !x.bot)?.name || this.sockets()[0]?.deserializeAttachment()?.name || 'guest',
      seated, bots, present, size: this.settings.size, clock: this.settings.clock, games: this.settings.games,
      shape: this.settings.shape, mix: this.settings.mix, neutral: this.settings.neutral, until: this.settings.until, custom: !!this.settings.code,
    } : null;
    const key = entry ? JSON.stringify(entry) : 'off';
    if (key === this.listedKey) return;
    try {
      if (entry) await this.lobby().add(entry); else await this.lobby().remove(this.room);
      this.listedKey = key;
      await this.persist();
    } catch (error) {
      logError('hb_lobby_sync_failed', error, { room: this.room });
    }
  }
}

export class HackenLobby extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    ctx.storage.sql.exec(`CREATE TABLE IF NOT EXISTS rooms (
      room TEXT PRIMARY KEY, entry TEXT NOT NULL, updated_at INTEGER NOT NULL)`);
  }

  add(entry) {
    const room = cleanRoom(entry?.room);
    if (!room) return;
    this.ctx.storage.sql.exec(
      `INSERT INTO rooms (room, entry, updated_at) VALUES (?, ?, ?)
       ON CONFLICT(room) DO UPDATE SET entry = excluded.entry, updated_at = excluded.updated_at`,
      room, JSON.stringify(entry), Date.now(),
    );
    this.ctx.storage.sql.exec('DELETE FROM rooms WHERE room NOT IN (SELECT room FROM rooms ORDER BY updated_at DESC LIMIT ?)', LOBBY_LIMIT);
  }

  remove(room) { this.ctx.storage.sql.exec('DELETE FROM rooms WHERE room = ?', cleanRoom(room)); }

  list() {
    this.ctx.storage.sql.exec('DELETE FROM rooms WHERE updated_at < ?', Date.now() - ROOM_TTL_MS);
    return this.ctx.storage.sql.exec('SELECT entry, updated_at FROM rooms ORDER BY updated_at DESC LIMIT 40').toArray()
      .map((r) => { try { return { ...JSON.parse(r.entry), ts: r.updated_at }; } catch { return null; } })
      .filter(Boolean);
  }
}
