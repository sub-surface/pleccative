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
  const p = new URLSearchParams({ room, name, ...extra });
  const ws = new WebSocket(`${WS}/hb/ws?${p}`, { headers: { Origin: BASE } });
  const c = { ws, name, state: null, role: null, token: null, errors: [], chats: [], waiters: [] };
  ws.onmessage = (ev) => {
    const m = JSON.parse(ev.data);
    if (m.type === 'welcome') { c.role = m.role; c.token = m.token; c.state = m.state; }
    if (m.type === 'state') c.state = m.state;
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
  ok(a.errors.includes('not a position code'), 'junk position codes are refused');

  // reconnect with the seat token reclaims the seat
  const token = b.token;
  b.ws.close();
  await wait(300);
  const b2 = client('ben', { token });
  await b2.open; await b2.until((x) => x.role !== null);
  ok(b2.role === '1', 'reconnecting with the token reclaims the seat');

  for (const p of [a, b2, c]) p.ws.close();
  console.log('all end-to-end checks pass');
  process.exit(0);
}

main().catch((e) => fail(e.message));
