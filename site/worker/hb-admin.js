// The admin page for three-player Hackenbush: ratings, rated games, open rooms, and flags for farming.
//
// Security, in order:
//   - the password is never stored: the Worker secret HB_ADMIN_HASH holds "pbkdf2$<iterations>$<salt b64>$<hash b64>"
//     (PBKDF2-SHA256); make one with `node site/scripts/admin-hash.mjs` and `wrangler secret put HB_ADMIN_HASH`;
//   - a login sets a session cookie `__Host-hb_admin` = "<expiry>.<random>.<HMAC>", signed with the Worker secret
//     HB_ADMIN_KEY: HttpOnly, Secure, SameSite=Strict, Path=/, eight hours; checked with a constant-time verify;
//   - logins are throttled per network (5 failures in 15 minutes) and, for networks that have never signed in,
//     globally (40 failures an hour); each attempt is reserved before the password is checked, so parallel
//     guesses cannot slip past (see HackenRatings.loginBegin);
//   - every state-changing request is a POST with a JSON body from this origin (Origin header checked), so a form
//     or a page elsewhere cannot drive it; the page has its own strict CSP (scripts from this path only), no
//     framing, no caching, no indexing;
//   - player names are untrusted: the page writes them with textContent only.
// Without both secrets the admin page answers 503 and does nothing.

const COOKIE = '__Host-hb_admin';
const SESSION_MS = 8 * 3600e3;
const enc = new TextEncoder();
const b64 = (buf) => btoa(String.fromCharCode(...new Uint8Array(buf)));
const unb64 = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));

const HEADERS = {
  'Content-Security-Policy': "default-src 'none'; script-src 'self'; style-src 'unsafe-inline'; connect-src 'self'; img-src 'self' data:; font-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'",
  'X-Frame-Options': 'DENY',
  'X-Content-Type-Options': 'nosniff',
  'Referrer-Policy': 'no-referrer',
  'Cache-Control': 'no-store',
  'X-Robots-Tag': 'noindex, nofollow',
  'Cross-Origin-Opener-Policy': 'same-origin',
  'Cross-Origin-Resource-Policy': 'same-origin',
};
const reply = (body, status = 200, type = 'application/json; charset=utf-8', extra = {}) =>
  new Response(typeof body === 'string' ? body : JSON.stringify(body), { status, headers: { 'content-type': type, ...HEADERS, ...extra } });

async function netOf(request) {
  const ip = request.headers.get('CF-Connecting-IP') || 'local';
  const d = await crypto.subtle.digest('SHA-256', enc.encode(`hb-admin-net:${ip}`));
  return b64(d).slice(0, 16);
}

/** Constant-time equality for two byte arrays of possibly different lengths. */
function sameBytes(a, b) {
  let diff = a.length ^ b.length;
  for (let i = 0; i < Math.max(a.length, b.length); i++) diff |= (a[i % a.length] || 0) ^ (b[i % b.length] || 0);
  return diff === 0;
}

async function checkPassword(password, stored) {
  const [kind, iter, salt, hash] = (stored || '').split('$');
  if (kind !== 'pbkdf2' || !iter || !salt || !hash) return false;
  const key = await crypto.subtle.importKey('raw', enc.encode(password), 'PBKDF2', false, ['deriveBits']);
  const bits = await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt: unb64(salt), iterations: Number(iter) }, key, 256);
  return sameBytes(new Uint8Array(bits), unb64(hash));
}

const hmacKey = (secret) => crypto.subtle.importKey('raw', enc.encode(secret), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign', 'verify']);

async function makeSession(secret) {
  const exp = Date.now() + SESSION_MS;
  const nonce = b64(crypto.getRandomValues(new Uint8Array(12))).replace(/[^A-Za-z0-9]/g, '');
  const body = `${exp}.${nonce}`;
  const sig = b64(await crypto.subtle.sign('HMAC', await hmacKey(secret), enc.encode(body))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  return `${body}.${sig}`;
}

async function validSession(request, secret) {
  const m = (request.headers.get('Cookie') || '').match(new RegExp(`(?:^|;\\s*)${COOKIE}=([^;]+)`));
  if (!m) return false;
  const [exp, nonce, sig] = m[1].split('.');
  if (!exp || !nonce || !sig || !(Number(exp) > Date.now())) return false;
  let raw;
  try { raw = unb64(sig.replace(/-/g, '+').replace(/_/g, '/') + '='.repeat((4 - (sig.length % 4)) % 4)); } catch { return false; }
  return crypto.subtle.verify('HMAC', await hmacKey(secret), raw, enc.encode(`${exp}.${nonce}`));
}

const sameOrigin = (request, url) => request.headers.get('Origin') === url.origin;

export async function handleAdmin(request, env, url) {
  const p = url.pathname;
  if (!env.HB_ADMIN_HASH || !env.HB_ADMIN_KEY) return reply('admin is not configured', 503, 'text/plain; charset=utf-8');
  const ratings = env.HB_RATINGS.get(env.HB_RATINGS.idFromName('global'));

  if (p === '/admin' || p === '/admin/') {
    if (request.method !== 'GET') return reply('method not allowed', 405, 'text/plain');
    return reply(PAGE, 200, 'text/html; charset=utf-8');
  }
  if (p === '/admin/admin.js') return reply(SCRIPT, 200, 'text/javascript; charset=utf-8');

  if (!p.startsWith('/admin/api/')) return reply('not found', 404, 'text/plain');
  const op = p.slice('/admin/api/'.length);
  if (op !== 'data' && (request.method !== 'POST' || !sameOrigin(request, url) || !(request.headers.get('content-type') || '').startsWith('application/json'))) {
    return reply({ error: 'refused' }, 403);
  }

  if (op === 'login') {
    const net = await netOf(request);
    const ticket = await ratings.loginBegin(net);
    if (ticket === null) return reply({ error: 'Too many attempts. Wait a while and try again.' }, 429);
    let password = '';
    try { password = String((await request.json()).password || '').slice(0, 200); } catch { /* empty */ }
    const ok = await checkPassword(password, env.HB_ADMIN_HASH);
    await ratings.loginResult(ticket, net, ok);
    if (!ok) return reply({ error: 'Wrong password.' }, 401);
    const cookie = `${COOKIE}=${await makeSession(env.HB_ADMIN_KEY)}; Path=/; HttpOnly; Secure; SameSite=Strict; Max-Age=${SESSION_MS / 1000}`;
    return reply({ ok: true }, 200, undefined, { 'Set-Cookie': cookie });
  }
  if (op === 'logout') return reply({ ok: true }, 200, undefined, { 'Set-Cookie': `${COOKIE}=; Path=/; HttpOnly; Secure; SameSite=Strict; Max-Age=0` });

  if (!(await validSession(request, env.HB_ADMIN_KEY))) return reply({ error: 'signed out' }, 401);
  if (op === 'data') {
    if (request.method !== 'GET') return reply({ error: 'refused' }, 405);
    const [data, rooms] = await Promise.all([ratings.adminData(), env.HB_LOBBY.get(env.HB_LOBBY.idFromName('global')).list()]);
    return reply({ ...data, rooms });
  }
  if (op === 'action') {
    let m = {};
    try { m = await request.json(); } catch { /* empty */ }
    const id = String(m.id || '').replace(/[^a-f0-9]/g, '').slice(0, 32);
    if (!['hide', 'unhide', 'reset'].includes(m.op) || !id) return reply({ error: 'bad action' }, 400);
    return reply(await ratings.adminAction(m.op, id));
  }
  return reply({ error: 'not found' }, 404);
}

const PAGE = `<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="robots" content="noindex, nofollow"><title>Hackenbush admin</title>
<style>
  :root { --ink: #111113; --soft: #6b6b73; --line: #dcdce0; --paper: #f4f4f2; --card: #fff; --r: #e0242b; --g: #11994a; --b: #1f5bff; --gold: #c79300; }
  * { box-sizing: border-box; }
  body { margin: 0; font: 15px/1.45 Palatino, "Book Antiqua", Georgia, serif; color: var(--ink); background: var(--paper); }
  main { max-width: 1120px; margin: 0 auto; padding: 1.6rem 1.2rem 4rem; }
  h1 { font-weight: normal; font-style: italic; margin: 0 0 1rem; } h1 span { color: var(--soft); font-size: 0.8em; }
  h2 { font-size: 0.78rem; letter-spacing: 0.14em; text-transform: uppercase; margin: 2rem 0 0.6rem; }
  .card { background: var(--card); border: 1px solid var(--line); border-radius: 2px; padding: 0.9rem 1rem; }
  button, input { font: inherit; border: 1px solid var(--line); background: var(--card); border-radius: 2px; padding: 0.3rem 0.7rem; color: var(--ink); }
  button { cursor: pointer; } button:hover { border-color: var(--ink); } button.primary { background: var(--ink); color: #fff; border-color: var(--ink); }
  button.link { border: 0; background: none; padding: 0 0.2rem; text-decoration: underline; color: var(--soft); }
  .login { max-width: 22rem; margin: 18vh auto 0; display: grid; gap: 0.6rem; }
  .err { color: var(--r); min-height: 1.3em; margin: 0; }
  .stats { display: grid; grid-template-columns: repeat(auto-fill, minmax(9rem, 1fr)); gap: 0.6rem; }
  .stats div b { display: block; font-size: 1.5rem; font-weight: normal; }
  .stats div span { color: var(--soft); font-size: 0.82rem; }
  table { width: 100%; border-collapse: collapse; font-size: 0.88rem; font-variant-numeric: lining-nums tabular-nums; }
  th, td { text-align: left; padding: 0.3rem 0.45rem; border-bottom: 1px solid var(--line); vertical-align: top; }
  th { font-weight: normal; color: var(--soft); font-size: 0.78rem; letter-spacing: 0.05em; text-transform: uppercase; cursor: pointer; }
  tr.f1 td:first-child { box-shadow: inset 3px 0 var(--gold); } tr.f2 td:first-child { box-shadow: inset 3px 0 var(--r); }
  tr.hidden td { color: var(--soft); text-decoration: line-through; }
  .flags li { margin: 0.25rem 0; } .flags .l2 { color: var(--r); } .flags .l1 { color: var(--gold); }
  .tag { font-size: 0.72rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--soft); margin-right: 0.4rem; }
  .soft { color: var(--soft); } .bar { display: flex; gap: 0.6rem; align-items: center; } .bar .sp { flex: 1; }
  .scroll { max-height: 32rem; overflow: auto; }
  .pos { color: var(--g); } .neg { color: var(--r); }
</style></head>
<body><main id="app"><p class="soft">Loading…</p></main><script src="/admin/admin.js"></script></body></html>`;

const SCRIPT = `'use strict';
(() => {
const app = document.getElementById('app');
const el = (tag, attrs = {}, ...kids) => { const n = document.createElement(tag); for (const [k, v] of Object.entries(attrs)) { if (k === 'class') n.className = v; else if (k.startsWith('on')) n.addEventListener(k.slice(2), v); else n.setAttribute(k, v); } for (const k of kids) n.append(k); return n; };
const post = (path, body) => fetch(path, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body), credentials: 'same-origin' });
const ago = (t) => { const s = (Date.now() - t) / 1000; return s < 90 ? Math.round(s) + 's ago' : s < 5400 ? Math.round(s / 60) + 'm ago' : s < 129600 ? Math.round(s / 3600) + 'h ago' : Math.round(s / 86400) + 'd ago'; };
let data = null, sortKey = 'rating', sortDir = -1, timer = null;

function login(msg = '') {
  clearInterval(timer);
  const pw = el('input', { type: 'password', placeholder: 'password', autocomplete: 'current-password', 'aria-label': 'password' });
  const err = el('p', { class: 'err', role: 'alert' }, msg);
  const go = async () => {
    err.textContent = '';
    const r = await post('/admin/api/login', { password: pw.value });
    pw.value = '';
    if (r.ok) load(); else { let e = 'Could not sign in.'; try { e = (await r.json()).error || e; } catch {} err.textContent = e; }
  };
  pw.addEventListener('keydown', (e) => { if (e.key === 'Enter') go(); });
  app.replaceChildren(el('div', { class: 'login card' }, el('h1', {}, 'Hackenbush admin'), pw, el('button', { class: 'primary', onclick: go }, 'Sign in'), err));
  pw.focus();
}

async function load() {
  const r = await fetch('/admin/api/data', { credentials: 'same-origin' });
  if (r.status === 401) return login();
  if (!r.ok) { app.replaceChildren(el('p', { class: 'err' }, 'Could not load (' + r.status + ').')); return; }
  data = await r.json();
  render();
  clearInterval(timer);
  timer = setInterval(() => { if (!document.hidden) refresh(); }, 30000);
}
async function refresh() { const r = await fetch('/admin/api/data', { credentials: 'same-origin' }); if (r.status === 401) return login('Your session ended.'); if (r.ok) { data = await r.json(); render(); } }

async function act(op, id, name) {
  if (op === 'reset' && !confirmReset(name)) return;
  const r = await post('/admin/api/action', { op, id });
  if (r.status === 401) return login('Your session ended.');
  refresh();
}
let armed = null;
function confirmReset(name) { if (armed === name) { armed = null; return true; } armed = name; setTimeout(() => { armed = null; }, 4000); alertLine('Press reset again to set ' + name + ' back to 1200.'); return false; }
function alertLine(t) { const n = document.getElementById('note'); if (n) n.textContent = t; }

function render() {
  const d = data, s = d.summary;
  const head = el('div', { class: 'bar' }, el('h1', {}, 'Hackenbush admin ', el('span', {}, 'updated ' + new Date(d.now).toLocaleTimeString())), el('span', { class: 'sp' }),
    el('button', { onclick: refresh }, 'refresh'), el('button', { onclick: async () => { await post('/admin/api/logout', {}); login('Signed out.'); } }, 'sign out'));
  const stat = (n, t) => el('div', { class: 'card' }, el('b', {}, String(n)), el('span', {}, t));
  const stats = el('div', { class: 'stats' }, stat(s.players, 'rated players'), stat(s.games24h, 'rated games, 24h'), stat(s.games7d, 'rated games, 7 days'),
    stat(d.rooms.length, 'open rooms listed'), stat(d.flags.length, 'flags'), stat(s.hidden, 'hidden players'), stat(s.failedLogins, 'failed logins, 1h'));

  const flags = el('ul', { class: 'flags card' });
  if (!d.flags.length) flags.append(el('li', { class: 'soft' }, 'Nothing suspicious.'));
  for (const f of d.flags) flags.append(el('li', { class: 'l' + f.level }, el('span', { class: 'tag' }, f.kind), f.text));

  const cols = [['name', 'player'], ['rating', 'rating'], ['peak', 'peak'], ['games', 'games'], ['wins', 'wins'], ['nets', 'networks'], ['created_at', 'first'], ['updated_at', 'last'], ['flag', 'flag']];
  const rows = [...d.players].sort((a, b) => (a[sortKey] > b[sortKey] ? 1 : a[sortKey] < b[sortKey] ? -1 : 0) * sortDir);
  const ptable = el('table', {}, el('thead', {}, el('tr', {}, ...cols.map(([k, t]) => el('th', { onclick: () => { sortDir = sortKey === k ? -sortDir : -1; sortKey = k; render(); } }, t + (sortKey === k ? (sortDir < 0 ? ' ↓' : ' ↑') : ''))), el('th', {}, ''))));
  const tb = el('tbody');
  for (const p of rows) {
    const tr = el('tr', { class: (p.flag ? 'f' + p.flag : '') + (p.hidden ? ' hidden' : '') });
    tr.append(el('td', { title: p.id }, p.name), el('td', {}, String(p.rating)), el('td', {}, String(p.peak)), el('td', {}, String(p.games)), el('td', {}, String(p.wins)),
      el('td', {}, String(p.nets)), el('td', {}, p.created_at ? ago(p.created_at) : '?'), el('td', {}, ago(p.updated_at)), el('td', {}, p.flag ? '●'.repeat(p.flag) : ''));
    tr.append(el('td', {}, el('button', { class: 'link', onclick: () => act(p.hidden ? 'unhide' : 'hide', p.id, p.name) }, p.hidden ? 'unhide' : 'hide'), el('button', { class: 'link', onclick: () => act('reset', p.id, p.name) }, 'reset')));
    tb.append(tr);
  }
  ptable.append(tb);

  const gtable = el('table', {}, el('thead', {}, el('tr', {}, ...['when', 'room', 'finishing order', 'plies', 'length', 'end', 'rules'].map((t) => el('th', {}, t)))));
  const gb = el('tbody');
  for (const g of d.games) {
    const order = el('td');
    g.players.forEach((p, i) => {
      if (i) order.append('  ·  ');
      if (p.bot) { order.append(el('span', { class: 'soft' }, 'bot (' + p.bot + ')')); return; }
      order.append(p.name + ' ', el('span', { class: p.delta >= 0 ? 'pos' : 'neg' }, (p.delta >= 0 ? '+' : '') + p.delta), el('span', { class: 'soft', title: 'network (hashed)' }, p.net ? ' ' + p.net : ''));
    });
    gb.append(el('tr', {}, el('td', {}, ago(g.at)), el('td', {}, g.room || ''), order, el('td', {}, String(g.plies ?? '')), el('td', {}, g.ms ? Math.round(g.ms / 1000) + 's' : ''), el('td', {}, g.reason || ''), el('td', {}, g.until)));
  }
  gtable.append(gb);

  const rooms = el('table', {}, el('thead', {}, el('tr', {}, ...['room', 'kind', 'host', 'seated', 'here', 'settings', 'updated'].map((t) => el('th', {}, t)))));
  const rb = el('tbody');
  for (const r of d.rooms) rb.append(el('tr', {}, el('td', {}, r.room), el('td', {}, r.kind), el('td', {}, r.host), el('td', {}, String(r.seated ?? '')), el('td', {}, String(r.present ?? '')),
    el('td', {}, [r.size && r.size * 3 + ' edges', r.clock, r.until].filter(Boolean).join(' · ')), el('td', {}, r.ts ? ago(r.ts) : '')));
  rooms.append(rb);

  app.replaceChildren(head, el('p', { id: 'note', class: 'soft', role: 'status' }), stats,
    el('h2', {}, 'Flags'), flags,
    el('h2', {}, 'Players'), el('div', { class: 'card scroll' }, ptable),
    el('h2', {}, 'Rated games, last 30 days'), el('div', { class: 'card scroll' }, gtable),
    el('h2', {}, 'Listed rooms'), el('div', { class: 'card scroll' }, d.rooms.length ? rooms : el('p', { class: 'soft' }, 'None right now.')),
    el('p', { class: 'soft' }, 'Flags: same-network = people sharing a network in one rated game; many-keys = three or more player keys seen from one network; one-sided-pair = the same pair five or more times this week with one ahead 85% of the time; quick-games = very short or resigned rated games against people; climber = 150 or more points in a day. A flag is a reason to look, not proof: households and classrooms share networks.'));
}
load();
})();`;
