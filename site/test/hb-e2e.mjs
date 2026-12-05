// End-to-end check against a running Worker:  node site/test/hb-e2e.mjs http://localhost:8799
// Three bot players play a whole three-game match through the real room Durable Object, with a spectator
// watching; then the analysis board is exercised. Exits non-zero on the first broken promise.
import * as H from '../src/scripts/hb.js';

const BASE = process.argv[2] || 'http://localhost:8799';
const WS = BASE.replace(/^http/, 'ws');
const room = 'e2e' + Math.random().toString(36).slice(2, 8);
const fail = (msg) => { console.error('FAIL:', msg); process.exit(1); };
const ok = (cond, msg) => { if (!cond) fail(msg); console.log('  ok', msg); };
const wait = (ms) => new Promise((r) => setTimeout(r, ms));

function client(name, extra = {}) {
  const p = new URLSearchParams({ room, name, ...extra });  // extra.room overrides
  const ws = new WebSocket(`${WS}/hb/ws?${p}`, { headers: { Origin: BASE } });
  const c = { ws, name, state: null, role: null, token: null, errors: [], chats: [], waiters: [] };
  ws.onmessage = (ev) => {
    const m = JSON.parse(ev.data);
    if (m.type === 'welcome') { c.role = m.role; c.token = m.token; c.state = m.state; }
    if (m.type === 'state') c.state = m.state;
    if (m.type === 'seat') { c.role = m.role; c.token = m.token; }
    if (m.type === 'error') c.errors.push(m.msg);
    if (m.type === 'chat') c.chats.push(m.text);
    c.waiters = c.waiters.filter((w) => !w(c));
  };
  c.send = (m) => ws.send(JSON.stringify(m));
  c.until = (pred, ms = 5000) => new Promise((res, rej) => {
    if (c.state && pred(c)) return res(c);
    const t = setTimeout(() => rej(new Error(`${name}: timed out`)), ms);
    c.waiters.push((x) => { if (x.state && pred(x)) { clearTimeout(t); res(x); return true; } return false; });
  });
  c.open = new Promise((res, rej) => { ws.onopen = res; ws.onerror = rej; });
  return c;
}

const colourOfSeat = (c, seat) => c.state.seats[seat]?.colour;

async function main() {
  console.log('room', room);
  const settings = JSON.stringify({ size: 3, clock: '1+2', games: 3 });
  const a = client('ana', { kind: 'game', settings });
  await a.open; await a.until((x) => x.role !== null);
  ok(a.role === '0' && a.token, 'first player gets seat 0 with a server token');

  const lobby = await (await fetch(`${BASE}/api/hb/lobby`)).json();
  ok(lobby.rooms.some((r) => r.room === room && r.seated === 1), 'the room is listed in the lobby');

  const b = client('ben'); const c = client('cy');
  await Promise.all([b.open, c.open]);
  await Promise.all([b.until((x) => x.role !== null), c.until((x) => x.role !== null)]);
  ok(b.role === '1' && c.role === '2', 'next two get seats 1 and 2');
  const players = [a, b, c];

  const colours = [[], [], []];
  for (let game = 0; game < 3; game++) {
    for (const p of players) p.send({ type: 'ready', on: true });
    await a.until((x) => x.state.phase === 'live');
    const s = a.state;
    ok(s.match.symmetric && H.isSymmetric(H.decode(s.match.code)), `game ${game + 1}: the position is symmetric`);
    for (let seat = 0; seat < 3; seat++) colours[seat].push(colourOfSeat(a, seat));

    if (game === 0) {
      const spec = client('spec');
      await spec.open; await spec.until((x) => x.role !== null);
      ok(spec.role === 'S', 'a fourth person watches');
      spec.send({ type: 'chat', text: 'psst, cut the left one' });
      await wait(300);
      ok(spec.errors.some((e) => /only the players/.test(e)) && !a.chats.length, 'spectators cannot chat during a game');
      spec.send({ type: 'an', op: 'new' });
      await wait(200);
      ok(spec.errors.some((e) => /locked/.test(e)), 'the analysis board is locked during a game');
      spec.ws.close();
    }

    // play the game out: each bot cuts a random legal edge on its turn
    let guard = 0, triedIllegal = false;
    while (a.state.phase === 'live' && guard++ < 400) {
      const st = H.replay(H.decode(a.state.match.code), a.state.game.actions);
      const seat = [0, 1, 2].find((i) => colourOfSeat(a, i) === st.turn);
      const p = players[seat];
      if (!triedIllegal) {
        const other = players[(seat + 1) % 3];
        const ply = a.state.game.actions.length;
        other.send({ type: 'cut', e: st.alive.findIndex((al, i) => al && st.pos.col[i] === st.turn), ply });
        await wait(150);
        ok(other.errors.includes('not your turn') && a.state.game.actions.length === ply, 'a cut out of turn is refused');
        triedIllegal = true;
      }
      const legal = st.alive.map((al, i) => (al && st.pos.col[i] === st.turn ? i : -1)).filter((i) => i >= 0);
      const ply = a.state.game.actions.length;
      p.send({ type: 'cut', e: legal[Math.floor(Math.random() * legal.length)], ply });
      await a.until((x) => x.state.game.actions.length > ply || x.state.phase !== 'live');
    }
    const g = a.state.match.games[game];
    ok(g && g.ranking.length === 3 && new Set(g.ranking).size === 3, `game ${game + 1} finished with a full ranking`);
    ok(a.state.analysis.code === a.state.match.code && a.state.analysis.actions.length === g.actions.length, 'the finished game is on the analysis board');
  }
  for (let seat = 0; seat < 3; seat++) ok(new Set(colours[seat]).size === 3, `seat ${seat} played ${colours[seat].join(', ')}: every colour once`);
  ok(a.state.phase === 'done' && a.state.match.scores.reduce((s, x) => s + x, 0) === 9, `match done, scores ${a.state.match.scores.join('/')} sum to 9`);

  // analysis: step back, branch with a cut, pass
  a.send({ type: 'an', op: 'goto', ply: 2 });
  await b.until((x) => x.state.analysis.cursor === 2);
  ok(true, 'stepping the shared board reaches everyone');
  const st = H.replay(H.decode(a.state.analysis.code), a.state.analysis.actions.slice(0, 2), true);
  const e = st.alive.findIndex((al, i) => al && st.pos.col[i] === st.turn);
  b.send({ type: 'an', op: 'act', a: e, ply: 2 });
  await c.until((x) => x.state.analysis.actions.length === 3 && x.state.analysis.by === 'ben');
  ok(true, 'a cut from an earlier ply branches the line, and says who made it');
  // A small random game can already be over three plies in; then a pass must be refused instead.
  const branched = H.replay(H.decode(c.state.analysis.code), c.state.analysis.actions, true);
  c.send({ type: 'an', op: 'act', a: 'p', ply: 3 });
  if (branched.over) {
    await wait(300);
    ok(c.errors.includes('illegal here') && c.state.analysis.actions.length === 3, 'a pass in a finished line is refused');
  } else {
    await a.until((x) => x.state.analysis.actions[3] === 'p');
    ok(true, 'pass hands the move on in analysis');
  }
  a.send({ type: 'an', op: 'load', code: 'bogus' });
  await wait(200);
  ok(a.errors.some((e) => /position code/.test(e)), 'junk position codes are refused');

  // reconnect with the seat token reclaims the seat
  const token = b.token;
  b.ws.close();
  await wait(300);
  const b2 = client('ben', { token });
  await b2.open; await b2.until((x) => x.role !== null);
  ok(b2.role === '1', 'reconnecting with the token reclaims the seat');

  for (const p of [a, b2, c]) p.ws.close();
  await botMatch();
  await seatsAndSettings();
  console.log('all end-to-end checks pass');
  process.exit(0);
}

// One person against two strong bots: the bots move by themselves, on the same clock, through the same rules.
async function botMatch() {
  const room2 = room + 'b';
  const key = [...crypto.getRandomValues(new Uint8Array(16))].map((b) => b.toString(16).padStart(2, '0')).join('');
  const me = client('solo', { room: room2, kind: 'game', bots: 'strong', unlisted: '1', pid: key, settings: JSON.stringify({ size: 3, clock: '1+2', games: 3, until: 'last' }) });
  await me.open; await me.until((x) => x.role !== null);
  ok(me.role === '0' && me.state.seats[1]?.bot === 'strong' && me.state.seats[2]?.bot === 'strong', 'bots fill the other two seats');
  for (let game = 0; game < 3; game++) {
    me.send({ type: 'ready', on: true });
    await me.until((x) => x.state.phase === 'live' || x.state.match?.games.length > game);
    let guard = 0;
    while (me.state.phase === 'live' && guard++ < 200) {
      const st = H.replay(H.decode(me.state.match.code), me.state.game.actions);
      if (st.turn === me.state.seats[0].colour) {
        const e = st.alive.findIndex((al, i) => al && H.canCut(st, i));
        const ply = me.state.game.actions.length;
        me.send({ type: 'cut', e, ply });
      }
      const n = me.state.game.actions.length;
      await me.until((x) => x.state.game.actions.length > n || x.state.phase !== 'live', 8000);
    }
    ok(me.state.match.games.length === game + 1, `bot game ${game + 1} finished (${me.state.match.games[game].actions.length} plies)`);
  }
  ok(me.state.phase === 'done', 'a three-game match against bots completes');
  ok(me.state.match.rated, 'a generated position with a clock is rated');
  await me.until((x) => x.state.match.games.every((g) => g.ratings), 5000);
  const board = await (await fetch(`${BASE}/api/hb/ratings`, { headers: { 'x-hb-key': key } })).json();
  ok(board.me?.games === 3, `the three games are on the rating list (now ${board.me?.rating})`);
  ok(me.state.match.games.every((g) => g.ratings[1].delta === 0 && g.ratings[1].rating === 1500), 'bots keep their fixed rating');
  ok(!JSON.stringify(board).includes(key), 'the key itself is never echoed back');
  me.ws.close();
}

async function seatsAndSettings() {
  const casual = client('one', { room: room + 'c', kind: 'game', pid: 'ab'.repeat(16), bots: 'easy', unlisted: '1', settings: JSON.stringify({ size: 3, clock: '10+2', games: 1 }) });
  await casual.open; await casual.until((x) => x.role !== null);
  ok(casual.state.rated === false && casual.state.settings.mix === 'tangled', 'a one-game match is casual (unrated), and colours default to tangled');
  casual.ws.close();

  const room3 = room + 's';
  const host = client('host', { room: room3, kind: 'game', settings: JSON.stringify({ size: 4, clock: 'none', games: 1 }) });
  await host.open; await host.until((x) => x.role !== null);
  ok(host.state.settings.clock === 'none' && host.state.settings.size === 4, 'settings from the link are applied');
  const w = client('watcher', { room: room3, watch: '1' });
  await w.open; await w.until((x) => x.role !== null);
  ok(w.role === 'S', 'watch=1 joins as a spectator even with free seats');
  w.send({ type: 'sit', seat: 2 });
  await w.until((x) => x.role === '2' && x.state.seats[2]?.name === 'watcher');
  ok(w.token && w.token.length >= 16, 'a spectator can take a free seat, with a server-minted token');
  host.send({ type: 'bot', seat: 1, level: 'easy' });
  await host.until((x) => x.state.seats[1]?.bot === 'easy');
  ok(true, 'the host can seat a bot');
  w.send({ type: 'bot', seat: 1, level: null });
  await wait(150);
  ok(w.errors.includes('only the host adds bots'), 'only the host changes bots');
  host.send({ type: 'bot', seat: 1, level: null });
  await host.until((x) => !x.state.seats[1]);
  ok(true, 'the host can remove a bot');
  // a custom position from the analysis board, and the rules switch
  const code = H.encode(H.stalks([2, 2, 1]));
  host.send({ type: 'an', op: 'load', code, actions: [] });
  await host.until((x) => x.state.analysis.code === code);
  host.send({ type: 'settings', settings: { code } });
  await host.until((x) => x.state.settings.code === code);
  ok(true, 'the host can play a custom position');
  host.send({ type: 'an', op: 'rules', until: 'first' });
  await host.until((x) => x.state.analysis.until === 'first');
  ok(true, 'the analysis board switches rules');
  host.send({ type: 'an', op: 'load', code, actions: [4, 4] });
  await wait(150);
  ok(host.errors.some((e) => /replay/.test(e)), 'a record that does not replay is refused with a reason');
  w.send({ type: 'stand' });
  await host.until((x) => !x.state.seats[2]);
  ok(true, 'a player can leave their seat between games');
  host.ws.close(); w.ws.close();
}

main().catch((e) => fail(e.message));
