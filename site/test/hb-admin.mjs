// The admin page against a running Worker with admin secrets set (see worker/hb-admin.js):
//   node site/test/hb-admin.mjs http://127.0.0.1:8799 <password>
// Checks the locks (no cookie, wrong origin, wrong type, forged cookie, wrong password, throttling) and that a
// farming session (three keys, one network, one-sided results) shows up as flags.
import * as H from '../src/scripts/hb.js';

const BASE = process.argv[2] || 'http://127.0.0.1:8799';
const PASSWORD = process.argv[3];
if (!PASSWORD) { console.error('usage: node hb-admin.mjs <base> <password>'); process.exit(2); }
const fail = (m) => { console.error('FAIL:', m); process.exit(1); };
const ok = (c, m) => { if (!c) fail(m); console.log('  ok', m); };
const wait = (ms) => new Promise((r) => setTimeout(r, ms));
const json = { 'content-type': 'application/json' };
// each run signs in from its own (made-up) address, so one run's throttle test does not lock out the next
const IP = { 'CF-Connecting-IP': `192.0.2.${1 + Math.floor(Math.random() * 250)}` };
const post = (path, body, headers = {}) => fetch(BASE + path, { method: 'POST', headers: { ...json, Origin: BASE, ...IP, ...headers }, body: JSON.stringify(body) });

async function farm(tag) {
  // three keys from one network play rated games; "a" always wins
  const keys = ['a', 'b', 'c'].map(() => [...crypto.getRandomValues(new Uint8Array(16))].map((x) => x.toString(16).padStart(2, '0')).join(''));
  const room = `farm${tag}`;
  const net = { 'CF-Connecting-IP': '203.0.113.7' };
  const mk = (name, key, extra = {}) => {
    const ws = new WebSocket(`${BASE.replace(/^http/, 'ws')}/hb/ws?${new URLSearchParams({ room, name, pid: key, ...extra })}`, { headers: { Origin: BASE, ...net } });
    const c = { ws, state: null, role: null, waiters: [] };
    ws.onmessage = (e) => { const m = JSON.parse(e.data); if (m.type === 'welcome') { c.role = m.role; c.state = m.state; } if (m.type === 'state') c.state = m.state; c.waiters = c.waiters.filter((w) => !w()); };
    c.until = (p, ms = 8000) => new Promise((res, rej) => { if (c.state && p(c)) return res(); const t = setTimeout(() => rej(new Error('timeout')), ms); c.waiters.push(() => (c.state && p(c) ? (clearTimeout(t), res(), true) : false)); });
    c.send = (m) => ws.send(JSON.stringify(m));
    return c;
  };
  const a = mk('farmer', keys[0], { kind: 'game', unlisted: '1', settings: JSON.stringify({ size: 3, clock: '10+2', games: 3 }) });
  await a.until((x) => x.role !== null);
  const b = mk('alt1', keys[1]); await b.until((x) => x.role !== null);
  const c = mk('alt2', keys[2]); await c.until((x) => x.role !== null);
  const P = [a, b, c];
  for (let game = 0; game < 3; game++) {
    for (const p of P) p.send({ type: 'ready', on: true });
    await a.until((x) => x.state.phase === 'live');
    // the two alts resign at once, so the farmer wins in no time
    const farmerColour = a.state.seats[0].colour;
    for (const p of [b, c]) p.send({ type: 'resign' });
    await a.until((x) => x.state.phase !== 'live');
    await a.until((x) => x.state.match.games.at(-1)?.ratings);
    void farmerColour;
  }
  for (const p of P) p.ws.close();
  return keys;
}

async function main() {
  const page = await fetch(`${BASE}/admin`);
  ok(page.status === 200 && /Hackenbush admin/.test(await page.text()), 'the page loads');
  const csp = page.headers.get('content-security-policy') || '';
  ok(/script-src 'self'/.test(csp) && /frame-ancestors 'none'/.test(csp) && page.headers.get('cache-control') === 'no-store', 'strict CSP, no framing, no caching');
  ok(page.headers.get('x-robots-tag')?.includes('noindex'), 'not indexed');
  ok((await fetch(`${BASE}/admin/api/data`)).status === 401, 'no data without a session');
  ok((await fetch(`${BASE}/admin/api/login`, { method: 'POST', headers: { ...json, ...IP }, body: JSON.stringify({ password: PASSWORD }) })).status === 403, 'a login without an Origin is refused');
  ok((await post('/admin/api/login', { password: PASSWORD }, { Origin: 'https://evil.example' })).status === 403, 'a login from another origin is refused');
  ok((await fetch(`${BASE}/admin/api/login`, { method: 'POST', headers: { 'content-type': 'application/x-www-form-urlencoded', Origin: BASE, ...IP }, body: `password=${encodeURIComponent(PASSWORD)}` })).status === 403, 'a form post is refused');

  const good = await post('/admin/api/login', { password: PASSWORD });
  ok(good.status === 200, 'the right password signs in');
  const cookie = good.headers.get('set-cookie') || '';
  ok(/^__Host-hb_admin=/.test(cookie) && /HttpOnly/.test(cookie) && /Secure/.test(cookie) && /SameSite=Strict/.test(cookie), 'the session cookie is __Host-, HttpOnly, Secure, SameSite=Strict');
  const session = cookie.split(';')[0];
  const data = await fetch(`${BASE}/admin/api/data`, { headers: { Cookie: session } });
  ok(data.status === 200 && Array.isArray((await data.json()).flags), 'the session reads the data');
  const [exp, nonce, sig] = session.split('=')[1].split('.');
  const forged = [`__Host-hb_admin=${Number(exp) + 1e9}.${nonce}.${sig}`, `__Host-hb_admin=${exp}.${nonce}x.${sig}`, `__Host-hb_admin=${exp}.${nonce}.${sig.slice(0, -2)}AA`, '__Host-hb_admin=1.2.3'];
  for (const f of forged) ok((await fetch(`${BASE}/admin/api/data`, { headers: { Cookie: f } })).status === 401, `a forged cookie is refused (${f.slice(16, 30)}…)`);
  ok((await post('/admin/api/action', { op: 'hide', id: 'ab' }, { Cookie: session, Origin: 'https://evil.example' })).status === 403, 'an action from another origin is refused');
  ok((await post('/admin/api/action', { op: 'hide', id: 'ab' })).status === 401, 'an action without a session is refused');

  // farming shows up
  const tag = Math.random().toString(36).slice(2, 7);
  const keys = await farm(tag);
  await wait(300);
  const d = await (await fetch(`${BASE}/admin/api/data`, { headers: { Cookie: session } })).json();
  const kinds = new Set(d.flags.map((f) => f.kind));
  ok(kinds.has('same-network'), 'three keys on one network in one rated game are flagged');
  ok(kinds.has('many-keys'), 'many keys from one network are flagged');
  ok(kinds.has('quick-games'), 'thrown (resigned) games are flagged');
  const farmer = d.players.find((p) => p.name === 'farmer' && p.flag);
  ok(farmer, `the farmer is marked in the player list (rating ${farmer?.rating})`);
  ok(!JSON.stringify(d).includes(keys[0]), 'player keys never appear, only their hashes');
  ok(!JSON.stringify(d).includes('203.0.113.7'), 'network addresses never appear, only hashes');
  const hide = await post('/admin/api/action', { op: 'hide', id: farmer.id }, { Cookie: session });
  ok(hide.status === 200 && (await hide.json()).ok, 'the admin can hide a player');
  const board = await (await fetch(`${BASE}/api/hb/ratings?n=100`)).json();
  ok(!board.players.some((p) => p.name === 'farmer'), 'a hidden player leaves the public list');
  ok((await (await post('/admin/api/action', { op: 'reset', id: farmer.id }, { Cookie: session })).json()).ok, 'and can be reset');

  ok((await post('/admin/api/logout', {}, { Cookie: session })).headers.get('set-cookie')?.includes('Max-Age=0'), 'sign out clears the cookie');

  // parallel guesses from a fresh network: the limit holds even when they arrive at once
  const burst = await Promise.all(Array.from({ length: 12 }, () => post('/admin/api/login', { password: 'nope' }, { 'CF-Connecting-IP': '198.51.100.9' })));
  const passed = burst.filter((r) => r.status === 401).length;
  ok(passed <= 5, `12 parallel guesses: only ${passed} reach the password check`);

  // throttling last, because it locks this network out for a while
  let locked = false;
  for (let i = 0; i < 8; i++) {
    const r = await post('/admin/api/login', { password: 'Conway|2025' });
    if (r.status === 429) { locked = true; ok(i >= 5, `wrong passwords are throttled after ${i} tries`); break; }
    if (r.status !== 401) fail(`wrong password gave ${r.status}`);
  }
  ok(locked, 'the throttle engages');
  ok((await post('/admin/api/login', { password: PASSWORD })).status === 429, 'even the right password waits out the lock');
  console.log('all admin checks pass');
}
main().catch((e) => fail(e.message));
