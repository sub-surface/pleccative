// Stress test against a running Worker:  node site/test/hb-stress.mjs http://localhost:8799
// Many rooms at once, a full room, racing and duplicate cuts, junk, floods and reconnect storms. Each check
// prints a line; the process exits non-zero on the first broken promise.
import * as H from '../src/scripts/hb.js';

const BASE = process.argv[2] || 'http://localhost:8799';
const WS = BASE.replace(/^http/, 'ws');
const tag = Math.random().toString(36).slice(2, 7);
const fail = (msg) => { console.error('FAIL:', msg); process.exit(1); };
const ok = (cond, msg) => { if (!cond) fail(msg); console.log('  ok', msg); };
const wait = (ms) => new Promise((r) => setTimeout(r, ms));

function client(room, name, extra = {}) {
  const p = new URLSearchParams({ room, name, ...extra });
  const ws = new WebSocket(`${WS}/hb/ws?${p}`, { headers: { Origin: BASE } });
  const c = { ws, name, state: null, role: null, token: null, errors: [], closed: null, waiters: [], msgs: 0 };
  ws.onmessage = (ev) => {
    c.msgs++;
    if (ev.data === 'pong') { c.pong = true; return; }
    const m = JSON.parse(ev.data);
    if (m.type === 'welcome') { c.role = m.role; c.token = m.token; c.state = m.state; }
    if (m.type === 'state') c.state = m.state;
    if (m.type === 'seat') { c.role = m.role; c.token = m.token; }
    if (m.type === 'error') c.errors.push(m.msg);
    if (m.type === 'fenced') c.fenced = true;
    c.waiters = c.waiters.filter((w) => !w(c));
  };
  ws.onclose = (ev) => { c.closed = ev.code; };
  c.send = (m) => ws.send(typeof m === 'string' ? m : JSON.stringify(m));
  c.until = (pred, ms = 8000) => new Promise((res, rej) => {
    if (c.state && pred(c)) return res(c);
    const t = setTimeout(() => rej(new Error(`${name}: timed out`)), ms);
    c.waiters.push((x) => { if (x.state && pred(x)) { clearTimeout(t); res(x); return true; } return false; });
  });
  c.open = new Promise((res, rej) => { ws.onopen = res; ws.onerror = () => rej(new Error(`${name}: could not connect`)); });
  return c;
}
const seated = async (c) => { await c.open; await c.until((x) => x.role !== null); return c; };

/** Three random players play one game to the end; returns cut round-trip times. */
async function playOut(players, ply0 = 0) {
  const a = players[0];
  const rtts = [];
  let guard = 0;
  while (a.state.phase === 'live' && guard++ < 300) {
    const st = H.replay(H.decode(a.state.match.code), a.state.game.actions, false, a.state.match.until);
    const seat = [0, 1, 2].find((i) => a.state.seats[i].colour === st.turn);
    const legal = st.alive.map((al, i) => (H.canCut(st, i) ? i : -1)).filter((i) => i >= 0);
    const ply = a.state.game.actions.length;
    const t0 = performance.now();
    players[seat].send({ type: 'cut', e: legal[Math.floor(Math.random() * legal.length)], ply });
    await a.until((x) => x.state.game.actions.length > ply || x.state.phase !== 'live');
    rtts.push(performance.now() - t0);
  }
  void ply0;
  return rtts;
}

async function manyRooms(n) {
  const t0 = performance.now();
  const results = await Promise.all(Array.from({ length: n }, async (_, k) => {
    const room = `st${tag}r${k}`;
    const settings = JSON.stringify({ size: 4, clock: 'none', games: 1, shape: ['bush', 'stalks', 'tangle'][k % 3], neutral: k % 2 });
    const a = await seated(client(room, `a${k}`, { kind: 'game', settings, unlisted: '1' }));
    const b = await seated(client(room, `b${k}`));
    const c = await seated(client(room, `c${k}`));
    for (const p of [a, b, c]) p.send({ type: 'ready', on: true });
    await a.until((x) => x.state.phase === 'live');
    const rtts = await playOut([a, b, c]);
    const done = a.state.phase === 'done' && a.state.match.games.length === 1;
    for (const p of [a, b, c]) p.ws.close();
    return { done, rtts };
  }));
  const all = results.flatMap((r) => r.rtts).sort((x, y) => x - y);
  ok(results.every((r) => r.done), `${n} rooms played a whole game at the same time (${all.length} cuts in ${Math.round(performance.now() - t0)} ms)`);
  console.log(`     cut round trip: median ${all[Math.floor(all.length / 2)].toFixed(1)} ms, p95 ${all[Math.floor(all.length * 0.95)].toFixed(1)} ms`);
}

async function fullRoom() {
  const room = `st${tag}full`;
  const host = await seated(client(room, 'host', { kind: 'game', settings: JSON.stringify({ size: 3, clock: 'none', games: 1 }) }));
  const b = await seated(client(room, 'b')), c = await seated(client(room, 'c'));
  const guests = [];
  for (let i = 0; i < 24; i++) guests.push(client(room, `g${i}`));
  await Promise.all(guests.map(seated));
  ok(guests.every((g) => g.role === 'S'), '24 spectators fit alongside three players');
  const extra = client(room, 'one-too-many');
  let refused = false;
  try { await extra.open; await wait(300); refused = extra.closed !== null || extra.role === null; } catch { refused = true; }
  ok(refused, 'the 25th spectator is turned away');
  // everyone sees a cut
  for (const p of [host, b, c]) p.send({ type: 'ready', on: true });
  await host.until((x) => x.state.phase === 'live');
  const st = H.replay(H.decode(host.state.match.code), []);
  const seat = [0, 1, 2].find((i) => host.state.seats[i].colour === st.turn);
  const mover = [host, b, c][seat];
  const e = st.alive.findIndex((al, i) => H.canCut(st, i));
  mover.send({ type: 'cut', e, ply: 0 });
  await Promise.all(guests.map((g) => g.until((x) => x.state.game?.actions.length === 1)));
  ok(true, 'a cut reaches all 27 sockets');

  // racing: all three players send a cut for the same ply at once; only the mover's counts
  const st1 = H.replay(H.decode(host.state.match.code), host.state.game.actions);
  const legalFor = (colour) => st1.alive.findIndex((al, i) => al && (st1.pos.col[i] === colour || st1.pos.col[i] === 'N'));
  for (const [i, p] of [host, b, c].entries()) p.send({ type: 'cut', e: legalFor(host.state.seats[i].colour), ply: 1 });
  await host.until((x) => x.state.game.actions.length >= 2 || x.state.phase !== 'live', 5000).catch(() => {});
  await wait(400);   // time for any wrongly accepted second cut to show up
  if (!(host.state.game.actions.length === 2 || host.state.phase !== 'live')) console.log('     debug', JSON.stringify({ actions: host.state.game.actions, phase: host.state.phase, code: host.state.match.code, seats: host.state.seats.map((x) => x.colour), errors: [host, b, c].map((p) => p.errors) }));
  ok(host.state.game.actions.length === 2 || host.state.phase !== 'live', 'three simultaneous cuts: exactly one is accepted');
  const refusals = [host, b, c].flatMap((p) => p.errors).filter((x) => /not your turn|out of date/.test(x)).length;
  ok(refusals >= 2, `the other two are refused (${refusals} refusals)`);

  // a double submit by the mover
  if (host.state.phase === 'live') {
    const st2 = H.replay(H.decode(host.state.match.code), host.state.game.actions);
    const s2 = [0, 1, 2].find((i) => host.state.seats[i].colour === st2.turn);
    const p = [host, b, c][s2];
    const e2 = st2.alive.findIndex((al, i) => H.canCut(st2, i));
    const before = p.errors.length;
    p.send({ type: 'cut', e: e2, ply: 2 });
    p.send({ type: 'cut', e: e2, ply: 2 });
    await wait(400);
    ok(host.state.game.actions.length === 3 || host.state.phase !== 'live', 'a double click counts once');
    ok(p.errors.length > before, 'the duplicate is refused as out of date');
  }
  for (const g of [host, b, c, ...guests]) g.ws.close();
}

async function junk() {
  const room = `st${tag}junk`;
  const a = await seated(client(room, 'a', { kind: 'analysis' }));
  const send0 = a.state.analysis.rev;
  for (const m of ['not json', '{}', '{"type":"nope"}', '{"type":"an","op":"act","a":"1","ply":-1}', '{"type":"an","op":"goto","ply":"x"}',
    '{"type":"an","op":"load","code":{"a":1}}', '{"type":"cut","e":1e9,"ply":0}', '{"type":"settings","settings":"evil"}', '{"type":"bot","seat":7,"level":"god"}',
    '{"type":"hover","e":-5}', '{"type":"chat","text":"\\u0000\\u0007hi"}', '{"type":"name","name":"<script>"}', JSON.stringify({ type: 'chat', text: 'x'.repeat(5000) })]) a.send(m);
  a.send('x'.repeat(20000));
  await wait(400);
  ok(a.closed === null, 'junk and oversized messages are ignored, the socket stays up');
  a.send({ type: 'an', op: 'new' });
  await a.until((x) => x.state.analysis.rev > send0);
  ok(true, 'the room still works after the junk');
  ok(!a.state.people.some((p) => /[<>]/.test(p.name)), 'names are cleaned');
  // ping is answered by the runtime
  a.send('ping');
  await wait(300);
  ok(a.pong, 'ping gets pong');
  // a burst over the rate limit closes the socket
  for (let i = 0; i < 45; i++) a.send({ type: 'sync' });
  for (let t = 0; t < 30 && a.closed === null; t++) await wait(100);
  ok(a.closed === 1008, 'a message flood is cut off (1008)');
}

async function reconnectStorm() {
  const room = `st${tag}rc`;
  const a = await seated(client(room, 'a', { kind: 'game', settings: JSON.stringify({ size: 3, clock: '1+2', games: 1 }) }));
  const b = await seated(client(room, 'b')), c = await seated(client(room, 'c'));
  for (const p of [a, b, c]) p.send({ type: 'ready', on: true });
  await a.until((x) => x.state.phase === 'live');
  let cur = b;
  const old = [];
  for (let i = 0; i < 10; i++) {
    const next = client(room, 'b', { token: b.token });
    await seated(next);
    old.push(cur);
    cur = next;
  }
  await wait(300);
  ok(cur.role === '1', 'ten reconnects in a row keep the seat');
  const n0 = old.map((o) => o.msgs);
  a.send({ type: 'chat', text: 'still here?' });
  await wait(400);
  ok(old.every((o) => o.fenced), 'every older tab holding the seat is told it was replaced');
  ok(old.every((o, i) => o.msgs === n0[i] && o.ws.readyState >= 2), 'and hears nothing more');
  ok(a.state.phase === 'live' && a.state.seats[1].online, 'the game carries on with the seat online');
  const stolen = client(room, 'thief', { token: 'f'.repeat(32) });
  await seated(stolen);
  ok(stolen.role === 'S', 'a made-up token gets no seat');
  for (const p of [a, c, cur, stolen]) p.ws.close();
}

async function hoverFlood() {
  const room = `st${tag}hv`;
  const people = [];
  for (let i = 0; i < 6; i++) people.push(await seated(client(room, `p${i}`, { kind: 'analysis' })));
  const before = people[0].msgs;
  for (let k = 0; k < 20; k++) for (const p of people) p.send({ type: 'hover', e: k % 5 });
  await wait(600);
  ok(people.every((p) => p.closed === null), 'six people pointing at once stay under the rate limit');
  ok(people[0].msgs - before >= 50, `pointers are relayed (${people[0].msgs - before} messages)`);
  for (const p of people) p.ws.close();
}

async function lobbyCap() {
  const rooms = [];
  for (let i = 0; i < 70; i++) rooms.push(client(`st${tag}l${i}`, `l${i}`, { kind: 'game', settings: JSON.stringify({ size: 3 }) }));
  await Promise.all(rooms.map(seated));
  await wait(500);
  const list = (await (await fetch(`${BASE}/api/hb/lobby`)).json()).rooms;
  ok(list.length <= 40, `the lobby lists at most 40 rooms (${list.length}) with 70 open`);
  for (const r of rooms) r.ws.close();
  await wait(600);
  const after = (await (await fetch(`${BASE}/api/hb/lobby`)).json()).rooms.filter((r) => r.room.startsWith(`st${tag}l`));
  ok(after.length === 0, 'rooms leave the lobby when everyone has gone');
}

async function main() {
  console.log('stress', tag);
  await manyRooms(20);
  await fullRoom();
  await junk();
  await reconnectStorm();
  await hoverFlood();
  await lobbyCap();
  console.log('all stress checks pass');
  process.exit(0);
}
main().catch((e) => fail(e.message));
