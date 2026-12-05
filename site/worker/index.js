// Cloudflare Worker for pleccative.subsurfaces.net.
// Static pages come from the ASSETS binding (Astro's dist/). The Worker adds security and caching headers,
// and serves a small JSON API that uses the same arithmetic as the site, so bots and other pages can compute with it:
//
//   GET /api/arms?op=combine&x=+5&y=|7        tug of war ◎          -> { result: "|2", why: "..." }
//   GET /api/arms?op=undo&x=|1&y=|2           every z with y ◎ z = x -> { results: ["+1", "−1"] }
//   GET /api/arms?op=multiply&x=-1&y=-1       sizes multiply, turns add
//   GET /api/arms?op=total&list=|5,4,-4       the fair (order-free) total
//   GET /api/plane?op=mul&x=<2,1,0>&y=<3,1,0> add | sub | mul | div | norm | factor in the Plane (Eisenstein integers)
//
// Arms numbers: +5, |7, -3 (the community's blue sign '-', which is not the Plane's |^2).
// Plane numbers: +3, |2, |^2 5, -4 (honest minus), <a,b,c> recipes, or sums like "+2 |3".
import * as A from '../src/scripts/arms.js';
import * as P from '../src/scripts/plec.js';
import { HackenRoom, HackenLobby, cleanRoom } from './hb-room.js';
import { HackenRatings, playerId } from './hb-ratings.js';
import { handleAdmin } from './hb-admin.js';

export { HackenRoom, HackenLobby, HackenRatings };

const SECURITY = {
  'X-Content-Type-Options': 'nosniff',
  'Referrer-Policy': 'strict-origin-when-cross-origin',
  'Permissions-Policy': 'camera=(), microphone=(), geolocation=()',
  'X-Frame-Options': 'SAMEORIGIN',
  'Content-Security-Policy':
    "default-src 'self'; img-src 'self' data:; media-src 'self'; style-src 'self' 'unsafe-inline'; script-src 'self' 'unsafe-inline'; font-src 'self'; connect-src 'self'; frame-ancestors 'self'",
};

const json = (body, status = 200) =>
  new Response(JSON.stringify(body, null, 2), {
    status,
    headers: {
      'content-type': 'application/json; charset=utf-8',
      'access-control-allow-origin': '*',
      'cache-control': 'public, max-age=3600',
      ...SECURITY,
    },
  });

function arms(q) {
  const op = q.get('op') || 'combine';
  if (op === 'total') {
    const list = (q.get('list') || '').split(',').filter((s) => s.trim()).map(A.parse);
    if (!list.length) throw new Error('give list=..., e.g. list=|5,4,-4');
    const f = A.fairTotal(list);
    return { op, input: list.map(A.show), totals: { '+': f.totals[0], '|': f.totals[1], '−': f.totals[2] }, takenOff: f.least, result: A.show(f.z) };
  }
  const x = A.parse(q.get('x') ?? ''), y = A.parse(q.get('y') ?? '');
  if (op === 'combine') { const { z, why } = A.combine(x, y); return { op, x: A.show(x), y: A.show(y), result: A.show(z), why }; }
  if (op === 'undo') { const zs = A.undo(x, y); return { op, x: A.show(x), y: A.show(y), results: zs.map(A.show), meaning: 'every z with y ◎ z = x' }; }
  if (op === 'multiply') return { op, x: A.show(x), y: A.show(y), result: A.show(A.multiply(x, y)) };
  throw new Error('op must be combine, undo, multiply or total');
}

function plane(q) {
  const op = q.get('op') || 'add';
  const x = P.parse(q.get('x') ?? '');
  if (!x) throw new Error('x is not a Plane number; try +3, |2, |^2 5, -4 or <2,1,0>');
  const out = (v) => ({ name: P.name(v), recipe: P.recipe(v), norm: P.norm(v) });
  if (op === 'norm') return { op, x: out(x) };
  if (op === 'factor') {
    const f = P.factor(x);
    if (!f) return { op, x: out(x), factors: null, note: '0 has no factorisation' };
    return { op, x: out(x), unit: P.unitName(f.unit), factors: f.factors.map(([p, e]) => ({ prime: out(p), power: e })) };
  }
  const y = P.parse(q.get('y') ?? '');
  if (!y) throw new Error('y is not a Plane number');
  if (op === 'add') return { op, x: out(x), y: out(y), result: out(P.add(x, y)) };
  if (op === 'sub') return { op, x: out(x), y: out(y), result: out(P.sub(x, y)) };
  if (op === 'mul') return { op, x: out(x), y: out(y), result: out(P.mul(x, y)) };
  if (op === 'div') {
    const d = P.div(x, y);
    if (!d) throw new Error('cannot divide by 0');
    const dm = P.divmod(x, y);
    return { op, x: out(x), y: out(y), exact: P.recipe(d.v, d.d), ...(dm ? { quotient: out(dm.q), remainder: out(dm.r) } : {}) };
  }
  throw new Error('op must be add, sub, mul, div, norm or factor');
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    // Three-player Hackenbush: one Durable Object per room, and a global lobby (worker/hb-room.js).
    if (url.pathname === '/hb/ws') {
      if (request.method !== 'GET') return new Response('method not allowed', { status: 405 });
      const origin = request.headers.get('Origin');
      if (origin && origin !== url.origin) return new Response('forbidden origin', { status: 403 });
      const room = cleanRoom(url.searchParams.get('room'));
      if (!room) return new Response('missing room', { status: 400 });
      return env.HB_ROOM.get(env.HB_ROOM.idFromName(room)).fetch(request);
    }
    if (url.pathname === '/api/hb/lobby') {
      const rooms = await env.HB_LOBBY.get(env.HB_LOBBY.idFromName('global')).list();
      return new Response(JSON.stringify({ rooms }), {
        headers: { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store', ...SECURITY },
      });
    }
    // The admin page and its API: everything about it is in hb-admin.js.
    if (url.pathname === '/admin' || url.pathname.startsWith('/admin/')) return handleAdmin(request, env, url);
    // The rating list; send your key in x-hb-key to see where you stand (the key itself is never stored).
    if (url.pathname === '/api/hb/ratings') {
      const n = Math.max(1, Math.min(100, Number(url.searchParams.get('n')) || 30));
      const id = await playerId(request.headers.get('x-hb-key'));
      const board = await env.HB_RATINGS.get(env.HB_RATINGS.idFromName('global')).top(n, id);
      return new Response(JSON.stringify(board), {
        headers: { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store', ...SECURITY },
      });
    }
    if (url.pathname.startsWith('/api/')) {
      if (request.method === 'OPTIONS') return new Response(null, { headers: { 'access-control-allow-origin': '*', 'access-control-allow-methods': 'GET' } });
      if (request.method !== 'GET') return json({ error: 'GET only' }, 405);
      try {
        if (url.pathname === '/api/arms') return json(arms(url.searchParams));
        if (url.pathname === '/api/plane') return json(plane(url.searchParams));
        if (url.pathname === '/api' || url.pathname === '/api/') return json({
          endpoints: {
            '/api/arms': ['?op=combine&x=+5&y=|7', '?op=undo&x=|1&y=|2', '?op=multiply&x=-1&y=-1', '?op=total&list=|5,4,-4'],
            '/api/plane': ['?op=mul&x=<2,1,0>&y=<3,1,0>', '?op=div&x=7&y=<3,1,0>', '?op=factor&x=7', '?op=norm&x=<5,2,0>'],
          },
          notation: 'Arms: +5, |7, -3 (one sign each). Plane: +3, |2, |^2 5, -4 (honest minus), <a,b,c>.',
        });
        return json({ error: 'unknown endpoint', endpoints: ['/api/arms', '/api/plane'] }, 404);
      } catch (e) {
        return json({ error: e.message }, 400);
      }
    }
    const res = await env.ASSETS.fetch(request);
    const h = new Headers(res.headers);
    for (const [k, v] of Object.entries(SECURITY)) h.set(k, v);
    const p = url.pathname;
    // Long caching only for a real hit: an immutable 404 (say, a request that lands mid-deploy) would stick in
    // browsers for a year and leave the page without its script.
    if (res.status >= 400) h.set('cache-control', 'no-store');
    else if (p.startsWith('/fonts/') || p.startsWith('/_astro/')) h.set('cache-control', 'public, max-age=31536000, immutable');
    else if (p.startsWith('/figs/') || p.endsWith('.pdf')) h.set('cache-control', 'public, max-age=86400');
    return new Response(res.body, { status: res.status, statusText: res.statusText, headers: h });
  },
};
