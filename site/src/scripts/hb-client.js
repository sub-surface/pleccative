// The /hackenbush page: setup and preview, rule windows, open rooms; and a room: game, shared analysis board,
// position editor, engine, review, game files. The server (worker/hb-room.js) is authoritative; this file only
// offers legal cuts (via hb.js, the same rules the server checks) and draws.
// Names and chat are untrusted: they are only ever written with textContent.
import * as H from './hb.js';
import * as PL from './plec.js';
import { fraction, daySeed } from './hb-solve.js';
import { drawTree, lastFell, Preview, svgEl, COL, INK } from './hb-draw.js';
import { DEMOS } from './hb-demos.js';
import { HB_FACTS, pickFresh } from './quotes.js';
import { SETUP, SIZE_TIP } from './hb-setup.js';

const GOLD = '#C79300', SOFT = '#8a8a93';
const $ = (id) => document.getElementById(id);
const el = (tag, attrs = {}, text = null) => {
  const n = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') n.className = v; else if (k.startsWith('on')) n.addEventListener(k.slice(2), v); else n.setAttribute(k, v);
  }
  if (text !== null) n.textContent = text;
  return n;
};
const store = {
  get: (k, d = null) => { try { return localStorage.getItem(k) ?? d; } catch { return d; } },
  set: (k, v) => { try { localStorage.setItem(k, v); } catch { /* private mode */ } },
};
const CLS = { R: 'r', G: 'g', B: 'b', N: 'soft' };
const colourSpan = (c, text = H.NAME[c]) => el('span', { class: CLS[c] }, text);
const PLACE = ['1st', '2nd', '3rd'];

/** An engine in a Web Worker; requests are promises. Separate workers keep a slow preview off the board. */
function makeEngine() {
  let w = null, seq = 0;
  const waits = new Map();
  const get = () => {
    if (!w) {
      w = new Worker(new URL('./hb-engine.js', import.meta.url), { type: 'module' });
      w.onmessage = (ev) => { const f = waits.get(ev.data.id); if (f) { waits.delete(ev.data.id); f(ev.data); } };
    }
    return w;
  };
  return (msg) => new Promise((res) => { const id = ++seq; waits.set(id, res); get().postMessage({ ...msg, id }); });
}
const boardEngine = makeEngine();
const previewEngine = makeEngine();

// ------------------------------------------------------------------ state
const S = {
  room: null, ws: null, retry: 0, closedOnPurpose: false, pending: null, pendingLoad: null,
  role: null, token: null, myId: null,
  state: null, skew: 0,
  tab: 'analysis', userTab: false,
  hover: null, others: new Map(), lastHoverSent: 0,
  board: { key: null, b: null, st: null, line: null },
  eng: { on: store.get('hb-engine') !== '0', key: null, result: null },
  review: { key: null, marks: null, busy: false },
  edit: null,
  cutSent: null, resignArmed: false, lastPong: 0,
  sound: store.get('hb-sound') === '1', ratedSeen: new Set(), turnKey: null,
};

/** This browser's secret player key: ratings belong to it (the server only ever sees a hash of it). */
function playerKey() {
  let k = store.get('hb-key');
  if (!k || !/^[a-f0-9]{32}$/.test(k)) {
    k = [...crypto.getRandomValues(new Uint8Array(16))].map((b) => b.toString(16).padStart(2, '0')).join('');
    store.set('hb-key', k);
  }
  return k;
}

// ------------------------------------------------------------------ sound: off unless asked for
let actx = null;
function tone(freqs, dur = 0.08, gain = 0.045, type = 'triangle') {
  if (!S.sound) return;
  try {
    actx ||= new AudioContext();
    const t0 = actx.currentTime + 0.01;
    freqs.forEach((f, i) => {
      const o = actx.createOscillator(), g = actx.createGain();
      const t = t0 + i * 0.09;
      o.type = type; o.frequency.setValueAtTime(f, t);
      g.gain.setValueAtTime(0, t);
      g.gain.linearRampToValueAtTime(gain, t + 0.004);
      g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
      o.connect(g).connect(actx.destination);
      o.start(t); o.stop(t + dur + 0.02);
    });
  } catch { /* no audio */ }
}
const snip = () => tone([2100, 1500], 0.045, 0.035, 'square');
const chime = () => tone([660, 990], 0.22, 0.05);
function syncSound() { $('hb-sound').textContent = S.sound ? 'sound on' : 'sound off'; $('hb-sound').classList.toggle('on', S.sound); }
function toggleSound() { S.sound = !S.sound; store.set('hb-sound', S.sound ? '1' : '0'); syncSound(); if (S.sound) chime(); }
const mySeat = () => (/^[012]$/.test(S.role) ? Number(S.role) : -1);
const myColour = () => (mySeat() >= 0 ? S.state?.seats?.[mySeat()]?.colour : null);
const isLive = () => S.state?.phase === 'live';
const isHost = () => mySeat() >= 0 && mySeat() === S.state?.host;

// ------------------------------------------------------------------ setup (lobby) preferences
const PREF_KEYS = ['size', 'shape', 'mix', 'neutral', 'until', 'clock', 'games', 'bot'];
const P = Object.assign({ size: 5, shape: 'bush', mix: 'tangled', neutral: 0, until: 'last', clock: '10+2', games: 3, bot: 'strong' },
  (() => { try { return JSON.parse(store.get('hb-setup') || '{}'); } catch { return {}; } })());
const savePrefs = () => store.set('hb-setup', JSON.stringify(Object.fromEntries(PREF_KEYS.map((k) => [k, P[k]]))));
const num = (k, v) => (['size', 'neutral', 'games'].includes(k) ? Number(v) : v);
if (!store.get('hb-setup-v2')) { P.mix = 'tangled'; store.set('hb-setup-v2', '1'); }   // the default changed to tangled
Object.assign(P, H.shapeOpts(P), { neutral: P.neutral });   // saved settings from before 'tangle' became a colour mix
const gameSettings = () => ({ size: P.size, shape: P.shape, mix: P.mix, neutral: P.neutral, until: P.until, clock: P.clock, games: P.games });

/** Wire a .seg[data-key] radio strip to an object, calling onChange after a pick. */
function wireSeg(seg, obj, key, onChange) {
  const btns = [...seg.querySelectorAll('button')];
  const sync = () => btns.forEach((b) => { const on = String(obj[key]) === b.dataset.v; b.setAttribute('aria-checked', String(on)); b.setAttribute('role', 'radio'); });
  btns.forEach((b) => b.addEventListener('click', () => { obj[key] = num(key, b.dataset.v); sync(); onChange?.(key); }));
  sync();
  return sync;
}

// ------------------------------------------------------------------ boot
export function boot() {
  const name = $('hb-name');
  name.value = store.get('hb-name') || '';
  name.addEventListener('change', () => store.set('hb-name', name.value.trim()));

  document.querySelectorAll('.hb-setup .seg[data-key]').forEach((seg) => wireSeg(seg, P, seg.dataset.key, (k) => { savePrefs(); if (k !== 'bot' && k !== 'clock' && k !== 'games') refreshPreview(); }));
  const size = $('hb-size');
  size.value = P.size;
  const sizeOut = () => { $('hb-size-out').textContent = `${P.size * 3} edges`; };
  sizeOut();
  size.addEventListener('input', () => { P.size = Number(size.value); sizeOut(); });
  size.addEventListener('change', () => { savePrefs(); refreshPreview(); });

  $('hb-create').addEventListener('click', () => create('game'));
  $('hb-bots').addEventListener('click', () => create('game', { bots: P.bot }));
  $('hb-analyse').addEventListener('click', () => create('analysis'));
  $('hb-join').addEventListener('click', () => joinTyped());
  $('hb-code').addEventListener('keydown', (e) => { if (e.key === 'Enter') joinTyped(); });
  $('hb-import').addEventListener('click', () => $('hb-file').click());
  $('hb-file').addEventListener('change', async (e) => { const f = e.target.files?.[0]; e.target.value = ''; if (f) importText(await f.text()); });
  $('hb-prev-new').addEventListener('click', () => refreshPreview());
  $('hb-sound').addEventListener('click', toggleSound);
  syncSound();
  $('hb-pz-practice').addEventListener('click', () => loadPuzzle(true));
  $('hb-pz-today').addEventListener('click', () => loadPuzzle(false));
  $('hb-pz-share').addEventListener('click', sharePuzzle);
  $('hb-key-copy').addEventListener('click', () => copy(playerKey(), $('hb-key-copy'), 'copied: keep it private'));
  $('hb-key-use').addEventListener('click', () => {
    const k = $('hb-key-in').value.trim().toLowerCase();
    if (!/^[a-f0-9]{32}$/.test(k)) { toast('A key is 32 characters of 0–9 and a–f.'); return; }
    store.set('hb-key', k);
    $('hb-key-in').value = '';
    toast('Key saved: your rating follows it.');
    refreshRatings();
  });
  loadPuzzle(false);

  $('hb-leave').addEventListener('click', () => { if (!guardLeave()) location.hash = ''; });
  $('hb-copylink').addEventListener('click', () => copy(`${location.origin}/hackenbush#r=${S.room}`, $('hb-copylink'), 'link copied'));
  $('hb-export').addEventListener('click', exportRecord);
  document.querySelectorAll('.hb-tabs button').forEach((b) => b.addEventListener('click', () => {
    if (b.disabled) return;
    S.tab = b.dataset.view; S.userTab = true; render();
  }));
  document.querySelectorAll('#hb-antools button').forEach((b) => b.addEventListener('click', () => analysisTool(b.dataset.an)));
  wireEditor();
  $('hb-chatin').addEventListener('keydown', (e) => {
    if (e.key !== 'Enter') return;
    const text = e.target.value.trim();
    if (text) send({ type: 'chat', text });
    e.target.value = '';
  });
  wireDrop();
  document.addEventListener('keydown', onKey);
  window.addEventListener('hashchange', route);
  window.addEventListener('beforeunload', (e) => { if (isLive() && mySeat() >= 0) { e.preventDefault(); e.returnValue = ''; } });
  document.addEventListener('visibilitychange', () => {
    if (!document.hidden) { document.title = baseTitle; if (S.room && !S.ws) connect(); }
  });
  window.addEventListener('online', () => { if (S.room && !S.ws) connect(); });
  setInterval(tick, 250);
  setInterval(heartbeat, 20000);
  addKeyRows();
  buildDemos();
  showFact();
  route();
}
const baseTitle = document.title;

function myName() {
  const v = $('hb-name').value.trim() || store.get('hb-name') || '';
  return v || 'guest';
}
const newRoomId = () => [...crypto.getRandomValues(new Uint8Array(6))].map((b) => 'abcdefghjkmnpqrstuvwxyz23456789'[b % 31]).join('');

function create(kind, extra = {}) {
  store.set('hb-name', myName());
  S.pending = { kind, settings: gameSettings(), unlisted: $('hb-private').checked || !!extra.bots, ...extra };
  location.hash = `r=${newRoomId()}`;
}

function joinTyped() {
  const raw = $('hb-code').value.trim();
  const m = raw.match(/r=([a-z0-9_-]+)/i) || raw.match(/^([a-z0-9_-]{3,40})$/i);
  if (m) { store.set('hb-name', myName()); location.hash = `r=${m[1].toLowerCase()}`; }
  else if (raw) toast('That is not a room code or link.');
}

function route() {
  const q = new URLSearchParams(location.hash.slice(1));
  // links that open a position on a fresh analysis board: #stalks=a,b,c or #an=<code>&m=<moves>&u=<rules>
  if (q.has('stalks') || q.has('an')) {
    let code = null, actions = [], until = 'last', cursor = null;
    if (q.has('stalks')) {
      const v = q.get('stalks').split(',').map(Number);
      const pos = v.length === 3 && v.every((x) => Number.isInteger(x) && x >= 0 && x <= 30) ? H.stalks(v) : null;
      code = pos ? H.encode(pos) : null;
    } else {
      try {
        const rec = H.fromRecord({ position: q.get('an'), moves: (q.get('m') || '').split(',').filter(Boolean).map((a) => (/^\d+$/.test(a) ? Number(a) : a)), rules: { until: q.get('u') }, cursor: q.has('c') ? Number(q.get('c')) : undefined });
        ({ code, actions, until, cursor } = rec);
      } catch (e) { toast(e.message); }
    }
    if (code) {
      S.pending = { kind: 'analysis', settings: { ...gameSettings(), code, until }, unlisted: true };
      S.pendingLoad = actions.length ? { code, actions, until, cursor } : null;
      location.replace(`#r=${newRoomId()}`);
      return;
    }
  }
  const m = location.hash.match(/r=([a-z0-9_-]+)/i);
  if (m) openRoom(m[1].toLowerCase());
  else showLobby();
}

// ------------------------------------------------------------------ lobby: preview, rooms, demos, facts
let lobbyTimer = null, preview = null;
function showLobby() {
  closeSocket();
  S.room = null;
  S.edit = null;
  $('lobby').hidden = false;
  $('room').hidden = true;
  document.body.classList.remove('hb-in-room');
  document.title = baseTitle;
  refreshLobby();
  clearInterval(lobbyTimer);
  lobbyTimer = setInterval(() => { if (!document.hidden) refreshLobby(); }, 5000);
  refreshRatings();
  if (location.hash === '#puzzle') setTimeout(() => $('hb-puzzle').scrollIntoView({ block: 'center' }), 60);
  if (!preview) preview = new Preview($('hb-preview'), previewScript, { caption: $('hb-prev-cap'), interval: 560, hold: 2600, width: 0.075 });
}

function refreshPreview() { preview?.restart(previewScript); }

/** A fresh position with the chosen settings, played out by three bots in the preview engine. */
async function previewScript() {
  const seed = crypto.getRandomValues(new Uint32Array(1))[0];
  const pos = H.generate(seed, P.size, { shape: P.shape, mix: P.mix, neutral: P.neutral });
  const code = H.encode(pos);
  const levels = P.size <= 6 ? ['strong', 'strong', 'strong'] : ['easy', 'easy', 'easy'];
  const shapeName = { bush: 'bushes', stalks: 'stalks' }[P.shape];
  $('hb-prev-desc').textContent = `${P.size * 3} edges · ${shapeName}, ${P.mix} colours${P.neutral ? ` · ${P.neutral * 3} grey` : ''} · ${H.rulesOf(P.until).name.toLowerCase()}`;
  const r = await previewEngine({ op: 'playout', code, until: P.until, seed, levels });
  const actions = r.result || [];
  // captions: whose move, who went out, who won
  const st = H.start(pos, P.until);
  const R = (c) => `<span class="${CLS[c]}">${H.NAME[c]}</span>`;
  const captions = [`${R('R')} to move`];
  actions.forEach((a, k) => {
    const before = st.out.length;
    H.apply(st, a);
    const outs = st.out.slice(before);
    if (st.over) {
      const rank = H.ranking(st);
      captions[k + 1] = P.until === 'first' ? `${R(st.out[0])} is out first and loses.` : `${R(rank[0])} wins, ${R(rank[1])} second, ${R(rank[2])} third.`;
    } else if (outs.length) captions[k + 1] = `${outs.map(R).join(' and ')} ${outs.length > 1 ? 'are' : 'is'} out. ${R(st.turn)} to move.`;
    else captions[k + 1] = `${R(st.turn)} to move`;
  });
  const pauses = {};
  captions.forEach((c, k) => { if (/out|wins/.test(c)) pauses[k] = 900; });
  return { pos, actions, until: P.until, captions, pauses };
}

async function refreshLobby() {
  if (S.room) return;
  const box = $('hb-rooms');
  let rooms = [];
  try { rooms = (await (await fetch('/api/hb/lobby')).json()).rooms || []; } catch { /* offline */ }
  box.replaceChildren();
  if (!rooms.length) { box.append(el('p', { class: 'note' }, 'No open rooms right now. Make one and send the link to two friends, or play the bots.')); return; }
  for (const r of rooms) {
    const card = el('div', { class: 'card', role: 'button', tabindex: '0' });
    card.append(el('span', { class: 'eyebrow' }, r.kind === 'analysis' ? 'analysis board' : 'game room'));
    card.append(el('div', {}, r.host));
    if (r.kind === 'game') {
      const seats = el('span', { class: 'seats', title: `${r.seated} of 3 seats taken` });
      for (let i = 0; i < 3; i++) seats.append(el('i', { class: i < r.seated - (r.bots || 0) ? 'on' : i < r.seated ? 'bot' : '' }));
      card.append(seats);
      const bits = [r.custom ? 'custom position' : `${r.size * 3} edges${r.shape && r.shape !== 'bush' ? ` · ${r.shape}` : ''}${r.mix && r.mix !== 'tangled' ? ` · ${r.mix} colours` : ''}`,
        r.neutral ? `${r.neutral * 3} grey` : null, r.until === 'first' ? 'first out loses' : null,
        r.clock === 'none' ? 'no clock' : r.clock, r.games === 3 ? '3 games' : '1 game, casual'].filter(Boolean);
      card.append(el('small', { class: 'note' }, bits.join(' · ')));
    } else card.append(el('small', { class: 'note' }, `${r.present} here`));
    const go = () => { store.set('hb-name', myName()); location.hash = `r=${r.room}`; };
    card.addEventListener('click', go);
    card.addEventListener('keydown', (e) => { if (e.key === 'Enter') go(); });
    box.append(card);
  }
}

function buildDemos() {
  const box = $('hb-demos');
  for (const d of DEMOS) {
    const card = el('div', { class: 'card hb-demo' });
    const svg = svgEl('svg', { class: 'hb-board keep', role: 'img', 'aria-label': d.title });
    const cap = el('p', { class: 'hb-cap' });
    card.append(el('h3', {}, d.title), el('p', {}, d.blurb), svg, cap);
    box.append(card);
    new Preview(svg, () => d.script.call(d), { caption: cap, interval: 1300, hold: 3200, width: 0.07, minSpan: 4.2 });
  }
}

function showFact() {
  const box = $('hb-fact');
  const next = () => { box.querySelector('p').textContent = pickFresh(HB_FACTS, 'hb-fact').item; };
  next();
  box.hidden = false;
  $('hb-fact-next').addEventListener('click', next);
}

// ------------------------------------------------------------------ socket
function openRoom(room) {
  if (S.room === room && S.ws) return;
  closeSocket();
  clearInterval(lobbyTimer);
  Object.assign(S, { room, state: null, role: null, token: null, tab: 'analysis', userTab: false, others: new Map(), edit: null, cutSent: null });
  S.board = { key: null, b: null, st: null, line: null };
  S.review = { key: null, marks: null, busy: false };
  $('lobby').hidden = true;
  $('room').hidden = false;
  document.body.classList.add('hb-in-room');
  $('hb-roomname').textContent = `room ${room}`;
  $('hb-chatlog').replaceChildren();
  status('Connecting…');
  connect();
}

function connect() {
  const p = new URLSearchParams({ room: S.room, name: myName(), pid: playerKey() });
  const token = store.get(`hb-tok-${S.room}`);
  if (token) p.set('token', token);
  if (S.pending) {
    p.set('kind', S.pending.kind);
    p.set('settings', JSON.stringify(S.pending.settings));
    if (S.pending.unlisted) p.set('unlisted', '1');
    if (S.pending.bots) p.set('bots', S.pending.bots);
  }
  const ws = new WebSocket(`${location.protocol === 'https:' ? 'wss' : 'ws'}://${location.host}/hb/ws?${p}`);
  S.ws = ws;
  S.closedOnPurpose = false;
  S.lastPong = Date.now();
  ws.onmessage = (ev) => {
    if (S.ws !== ws) return;
    S.lastPong = Date.now();
    if (ev.data === 'pong') return;
    onMessage(JSON.parse(ev.data));
  };
  ws.onopen = () => { S.retry = 0; };
  ws.onclose = (ev) => {
    if (S.ws !== ws || S.closedOnPurpose) return;
    S.ws = null;
    S.cutSent = null;
    if (ev.code === 4000) return status('This seat was opened in another tab.');
    if (ev.code === 4002) return status('This room has expired. Leave to make a new one.');
    if (ev.code === 1008) toast('Too many messages; reconnecting.');
    S.retry = Math.min(S.retry + 1, 6);
    status('Reconnecting…');
    setTimeout(() => { if (S.room && !S.ws) connect(); }, 300 * 2 ** S.retry);
  };
}

/** Clients ping; the room answers without waking. A silent socket is treated as dead and replaced. */
function heartbeat() {
  if (!S.ws || S.ws.readyState !== 1) return;
  if (Date.now() - S.lastPong > 50000) { try { S.ws.close(); } catch { /* */ } return; }
  try { S.ws.send('ping'); } catch { /* closing */ }
}

function closeSocket() {
  if (S.ws) { S.closedOnPurpose = true; try { S.ws.close(1000); } catch { /* closed */ } }
  S.ws = null;
}

const send = (m) => { if (S.ws && S.ws.readyState === 1) { S.ws.send(JSON.stringify(m)); return true; } toast('Not connected yet.'); return false; };

function onMessage(m) {
  if (m.type === 'welcome') {
    S.pending = null;
    S.role = m.role; S.token = m.token; S.myId = m.id;
    if (m.token) store.set(`hb-tok-${S.room}`, m.token);
    setState(m.state);
    if (S.pendingLoad) { const L = S.pendingLoad; S.pendingLoad = null; send({ type: 'an', op: 'load', ...L }); }
  } else if (m.type === 'seat') {
    S.role = m.role; S.token = m.token;
    if (m.token) store.set(`hb-tok-${S.room}`, m.token);
  } else if (m.type === 'state') setState(m.state);
  else if (m.type === 'chat') chatLine(m);
  else if (m.type === 'hover') {
    if (m.e === null) S.others.delete(m.id); else S.others.set(m.id, { name: m.name, e: m.e, at: Date.now() });
    drawOverlay();
  } else if (m.type === 'error') { S.cutSent = null; toast(m.msg); render(); }
  else if (m.type === 'expired') status('This room has expired.');
  else if (m.type === 'fenced') {
    // this seat was opened in another tab: stop here rather than fight over it
    S.closedOnPurpose = true;
    try { S.ws?.close(); } catch { /* */ }
    S.ws = null;
    status('This seat was opened in another tab. Reload to take it back here.');
  }
}

function setState(state) {
  const before = S.state;
  S.state = state;
  S.skew = state.now - Date.now();
  S.cutSent = null;
  if (state.phase === 'live') { S.tab = 'game'; if (S.edit) S.edit = null; }
  else if (!S.userTab || before?.phase === 'live' || !state.game) S.tab = 'analysis';
  if (before?.phase === 'live' && state.phase !== 'live' && state.game) announceEnd(state);
  if (before && before.phase !== 'live' && state.phase === 'live') sysLine(`Game ${state.match.gameNo + 1} of ${state.match.total} has started.`);
  S.resignArmed = false;
  render();
  announceRatings(state, !before);
  // a snip for every cut in a live game, a chime when it becomes your move
  if (state.game && state.match) {
    const key = `${state.match.code}|${state.match.gameNo}|${state.game.actions.length}`;
    if (before && key !== S.turnKey && state.game.status === 'live') {
      if (state.game.actions.length) snip();
      if (myColour() && shownTurn() === myColour()) setTimeout(chime, 120);
    }
    S.turnKey = key;
  }
  // a gentle nudge when it becomes your move in a hidden tab
  if (isLive() && myColour() && shownTurn() === myColour() && document.hidden) document.title = `● Your move · ${baseTitle}`;
}

// ------------------------------------------------------------------ what the board shows
function shown() {
  const s = S.state;
  if (!s) return null;
  if (S.tab === 'game' && s.game && s.match) {
    return { code: s.match.code, actions: s.game.actions, analysis: false, all: s.game.actions, cursor: s.game.actions.length, until: s.match.until || 'last' };
  }
  const A = s.analysis;
  return { code: A.code, actions: A.actions.slice(0, A.cursor), analysis: true, all: A.actions, cursor: A.cursor, until: A.until || 'last' };
}

function shownState() {
  const v = shown();
  if (!v) return null;
  const pos = H.decode(v.code);
  try { return { v, pos, st: H.replay(pos, v.actions, true, v.until) }; } catch { return null; }
}

function canInteract(st, e) {
  if (!st || st.over || !H.canCut(st, e)) return false;
  const v = shown();
  if (v.analysis) return !isLive();
  return isLive() && myColour() === st.turn && S.cutSent === null;
}

// ------------------------------------------------------------------ render
function render() {
  if (!S.state) return;
  const s = S.state;
  document.querySelectorAll('.hb-tabs button').forEach((b) => {
    b.setAttribute('aria-selected', String(b.dataset.view === S.tab));
    b.setAttribute('aria-checked', String(b.dataset.view === S.tab));
    b.disabled = b.dataset.view === 'game' ? !s.game : isLive();
    b.hidden = s.kind === 'analysis' && b.dataset.view === 'game';
  });
  const X = shownState();
  drawBoard(X);
  renderStatus(X);
  renderPlayers();
  renderActions();
  renderValue(X);
  renderEngine(X);
  renderSettings();
  renderMoves(X);
  renderPeople();
  renderTools(X);
}

function renderTools(X) {
  const analysis = !!(X && X.v.analysis) && !isLive();
  $('hb-antools').hidden = !analysis || !!S.edit;
  $('hb-editbar').hidden = !S.edit;
  if (!analysis) return;
  $('hb-ply').textContent = `ply ${X.v.cursor} / ${X.v.all.length}`;
  const q = (k) => document.querySelector(`[data-an="${k}"]`);
  q('engine').classList.toggle('on', S.eng.on);
  q('rules').textContent = X.v.until === 'first' ? 'first out' : 'last standing';
  q('review').classList.toggle('on', S.review.key === lineKey(X.v));
  q('play').hidden = !(S.state.kind === 'game' && isHost());
  q('play').classList.toggle('on', S.state.settings?.code === X.v.code);
  q('prev').disabled = q('first').disabled = X.v.cursor === 0;
  q('next').disabled = q('last').disabled = X.v.cursor >= X.v.all.length;
}

function status(text) { $('hb-status').textContent = text; }

function renderStatus(X) {
  const s = S.state, box = $('hb-status');
  box.replaceChildren();
  if (S.edit) { box.append(editStatus()); return; }
  if (!X) return;
  const { st, v } = X;
  if (!v.analysis) {
    if (st.over) return box.append(...resultLine(s.game.ranking));
    const mine = myColour() === st.turn;
    if (mine && S.cutSent !== null) return box.append('Sending…');
    box.append(mine ? el('b', {}, 'Your move: ') : '', colourSpan(st.turn), mine ? ' — cut one of your edges' : ' to move');
    if (!mine && s.seats[s.seats.findIndex((x) => x?.colour === st.turn)]?.bot) box.append(' (thinking)');
    return;
  }
  if (s.kind === 'game' && s.phase === 'waiting') {
    const n = s.seats.filter(Boolean).length;
    box.append(n < 3 ? `Waiting for players: ${n} of 3. Meanwhile the board is everyone’s to explore.` : 'Everyone is here. Ready up to start.');
    return;
  }
  if (st.over) {
    const rank = H.ranking(st);
    box.append('Over: ');
    if (st.until === 'first') box.append(colourSpan(st.out[0]), ' is out first');
    else rank.forEach((c, k) => { if (k) box.append(' · '); box.append(colourSpan(c), ` ${PLACE[k]}`); });
    return;
  }
  box.append(colourSpan(st.turn), ' to move');
  if (s.analysis.by) box.append(el('span', { class: 'soft' }, ` · last change by ${s.analysis.by}`));
}

function resultLine(ranking) {
  const s = S.state;
  const g = s.match.games.at(-1);
  const out = [];
  ranking.forEach((seat, place) => {
    const c = g?.colours?.[seat] || s.seats[seat]?.colour;
    if (s.match.until === 'first') { if (place === 2) out.push(colourSpan(c, s.seats[seat]?.name || H.NAME[c]), ' was out first'); return; }
    out.push(place ? ' · ' : 'Winner: ', colourSpan(c, s.seats[seat]?.name || H.NAME[c]));
    if (place) out.push(` ${PLACE[place]}`);
  });
  return out;
}

/** Rating changes arrive a moment after a rated game ends; say them once (not again for someone joining late). */
function announceRatings(s, silent) {
  (s.match?.games || []).forEach((g, i) => {
    if (!g.ratings) return;
    const key = `${s.room}|${s.match.code}|${s.match.seed}|${i}`;
    if (S.ratedSeen.has(key)) return;
    S.ratedSeen.add(key);
    if (silent) return;
    const parts = Object.entries(g.ratings).filter(([, r]) => !r.bot)
      .map(([seat, r]) => `${s.seats[seat]?.name || '?'} ${r.rating} (${r.delta >= 0 ? '+' : '−'}${Math.abs(r.delta)})`);
    if (parts.length) sysLine(`Ratings: ${parts.join(', ')}.`);
  });
}

function announceEnd(s) {
  const g = s.match?.games?.at(-1);
  if (!g) return;
  const names = g.ranking.map((seat) => s.seats[seat]?.name || '?');
  const why = { resign: 'after a resignation', time: 'on time', abandon: 'after someone left' }[s.game.endReason] || '';
  sysLine(s.match.until === 'first'
    ? `Game ${s.match.games.length} over: ${names[2]} was out first${why ? ` (${why})` : ''}. It is on the analysis board now.`
    : `Game ${s.match.games.length} over${why ? ` ${why}` : ''}: ${names[0]} wins, ${names[1]} second, ${names[2]} third. It is on the analysis board now.`);
  if (s.phase === 'done') {
    const sc = s.match.scores.map((x, i) => `${s.seats[i]?.name || '?'} ${x}`).join(', ');
    sysLine(`Match over. Points: ${sc}.`);
  }
}

function fmtClock(ms) {
  if (ms === null || ms === undefined) return '';
  const t = Math.max(0, Math.ceil(ms / 1000));
  return t >= 3600 ? '∞' : `${Math.floor(t / 60)}:${String(t % 60).padStart(2, '0')}`;
}

function clockOf(colour) {
  const g = S.state?.game;
  if (!g?.clock) return null;
  let ms = g.clock[colour];
  if (isLive() && shownTurn() === colour) ms -= Date.now() + S.skew - g.turnAt;
  return ms;
}

let turnCache = { key: null, turn: null };
function shownTurn() {
  const s = S.state;
  if (!s?.game || !s.match) return null;
  const key = `${s.match.code}|${s.game.actions.length}`;
  if (turnCache.key !== key) {
    try { turnCache = { key, turn: H.replay(H.decode(s.match.code), s.game.actions, false, s.match.until).turn }; } catch { turnCache = { key, turn: null }; }
  }
  return turnCache.turn;
}

function renderPlayers() {
  const s = S.state, box = $('hb-players');
  box.replaceChildren();
  if (s.kind === 'analysis') {
    box.append(el('span', { class: 'eyebrow' }, 'Analysis board'));
    box.append(el('p', { class: 'note' }, 'Everyone here shares this board: cut, step through, edit the position, open a game file. “pass” hands the move on.'));
    return;
  }
  const head = s.match ? `Game ${Math.min(s.match.gameNo + 1, s.match.total)} of ${s.match.total}` : 'Players';
  const eb = el('span', { class: 'eyebrow' }, head);
  eb.append(el('span', { class: 'hb-ratedchip', title: s.rated ? 'this match changes ratings' : 'unrated: a casual game (one game, no clock, or a custom position)' }, s.rated ? 'rated' : 'casual'));
  box.append(eb);
  const order = [0, 1, 2];
  if (s.match) order.sort((a, b) => 'RGB'.indexOf(s.seats[a]?.colour) - 'RGB'.indexOf(s.seats[b]?.colour));
  let outs = [];
  if (s.game && s.match) { try { outs = H.replay(H.decode(s.match.code), s.game.actions, false, s.match.until).out; } catch { /* */ } }
  const turn = isLive() ? shownTurn() : null;
  const me = mySeat();
  for (const i of order) {
    const seat = s.seats[i];
    const c = seat?.colour;
    const row = el('div', { class: 'hb-seat' });
    if (!seat || !seat.online) row.classList.add('off');
    if (c && outs.includes(c) && s.game) row.classList.add('out');
    if (c && c === turn) row.classList.add('turn');
    const sw = el('span', { class: 'sw' });
    if (c) sw.style.background = COL[c];
    const nm = el('span', { class: 'nm' });
    nm.append(seat ? seat.name : 'empty seat');
    if (seat?.rating) nm.append(el('span', { class: 'rt', title: seat.provisional ? 'provisional: fewer than twelve rated games' : 'rating' }, `${seat.rating}${seat.provisional ? '?' : ''}`));
    if (i === me) nm.append(el('small', {}, 'you'));
    if (seat && i === s.host) nm.append(el('small', {}, 'host'));
    if (seat && !seat.bot && !seat.online) nm.append(el('small', {}, 'away'));
    const clk = el('span', { class: 'clk', 'data-colour': c || '' });
    if (!isLive()) clk.textContent = seat?.bot ? '' : seat?.ready ? 'ready' : '';
    else { const ms = clockOf(c); clk.textContent = fmtClock(ms); if (ms !== null && ms < 15000) clk.classList.add('low'); }
    const pts = el('span', { class: 'pts' }, s.match ? `${s.match.scores[i]} pt` : '');
    row.append(sw, nm, clk, pts);
    // seat controls between games
    if (!isLive()) {
      const ctl = el('span', { class: 'ctl' });
      if (!seat && me < 0) ctl.append(el('button', { class: 'link', onclick: () => send({ type: 'sit', seat: i }) }, 'sit here'));
      if (!seat && isHost()) {
        ctl.append(el('button', { class: 'link', onclick: () => send({ type: 'bot', seat: i, level: 'easy' }) }, '+ easy bot'));
        ctl.append(el('button', { class: 'link', onclick: () => send({ type: 'bot', seat: i, level: 'strong' }) }, '+ strong bot'));
      }
      if (seat?.bot && isHost()) ctl.append(el('button', { class: 'link', onclick: () => send({ type: 'bot', seat: i, level: null }) }, 'remove bot'));
      if (i === me) ctl.append(el('button', { class: 'link', onclick: () => send({ type: 'stand' }) }, 'leave seat'));
      if (ctl.childNodes.length) row.append(ctl);
    }
    box.append(row);
  }
  if (s.match && !s.match.symmetric) box.append(el('p', { class: 'note' }, 'Custom position: not symmetric, so not guaranteed fair.'));
  else if (s.settings?.code && !s.match) box.append(el('p', { class: 'note' }, 'The next match uses a custom position.'));
}

function tick() {
  if ($('room').hidden) return;
  if (isLive()) {
    for (const clk of document.querySelectorAll('.hb-seat .clk')) {
      const c = clk.dataset.colour;
      if (!c) continue;
      const ms = clockOf(c);
      clk.textContent = fmtClock(ms);
      clk.classList.toggle('low', ms !== null && ms < 15000);
    }
  }
  const now = Date.now();
  let gone = false;
  for (const [id, o] of S.others) if (now - o.at > 8000) { S.others.delete(id); gone = true; }
  if (gone) drawOverlay();
}

function renderActions() {
  const s = S.state, box = $('hb-actions');
  box.replaceChildren();
  const seat = mySeat();
  if (s.kind !== 'game') return;
  if (seat < 0) {
    if (!isLive() && s.seats.some((x) => !x)) box.append(el('p', { class: 'note' }, 'You are watching. Take a free seat above, or wait for the next game.'));
    return;
  }
  if (isLive()) {
    const b = el('button', {}, S.resignArmed ? 'Really resign?' : 'Resign');
    b.addEventListener('click', () => {
      if (!S.resignArmed) { S.resignArmed = true; renderActions(); setTimeout(() => { S.resignArmed = false; renderActions(); }, 3000); }
      else send({ type: 'resign' });
    });
    box.append(b);
    return;
  }
  const ready = !!s.seats[seat]?.ready;
  const label = ready ? 'Not ready' : s.phase === 'between' ? 'Ready for the next game' : s.phase === 'done' ? 'Ready for a new match' : 'Ready';
  const b = el('button', { class: ready ? '' : 'primary' }, label);
  b.addEventListener('click', () => send({ type: 'ready', on: !ready }));
  box.append(b);
  if (s.seats.some((x) => !x)) box.append(el('span', { class: 'note' }, s.seats.filter((x) => !x).length === 1 ? 'one seat free' : 'two seats free'));
}

// the same options and tooltips as the lobby (hb-setup.js), with the tree size as a strip of edge counts
const SETTING_SEGS = [
  ['size', 'Tree', SIZE_TIP, [3, 4, 5, 6, 7, 8, 9, 10].map((n) => [String(n), String(n * 3), `${n * 3} edges, ${n} per arm`])],
  ...SETUP,
];

function renderSettings() {
  const s = S.state, box = $('hb-settings');
  const show = s.kind === 'game' && isHost() && !isLive();
  box.hidden = !show;
  if (!show) return;
  box.replaceChildren(el('span', { class: 'eyebrow' }, 'Room settings'));
  for (const [key, label, tip, opts] of SETTING_SEGS) {
    if (s.settings.code && ['size', 'shape', 'mix', 'neutral'].includes(key)) continue;
    const row = el('div', { class: 'hb-opt' });
    const seg = el('div', { class: 'seg', role: 'radiogroup' });
    for (const [v, t, vt] of opts) seg.append(el('button', { 'data-v': v, 'data-tip': vt }, t));
    wireSeg(seg, { [key]: s.settings[key] }, key, () => {
      const v = seg.querySelector('[aria-checked="true"]').dataset.v;
      send({ type: 'settings', settings: { [key]: num(key, v) } });
    });
    row.append(el('span', { class: 'lbl', tabindex: '0', 'data-tip': tip }, label), seg);
    box.append(row);
  }
  if (s.settings.code) {
    const p = el('p', { class: 'note' }, 'Playing a custom position. ');
    p.append(el('button', { class: 'link', onclick: () => send({ type: 'settings', settings: { code: null } }) }, 'back to fair generated positions'));
    box.append(p);
  } else box.append(el('p', { class: 'note' }, 'Changing a setting starts a fresh match. To play your own position, build it on the analysis board and press “play this”.'));
}

// ------------------------------------------------------------------ the value card: a pleccative number and its walk
function renderValue(X) {
  const box = $('hb-value');
  box.replaceChildren();
  if (S.edit) { valueOfEdit(box); return; }
  if (!X) return;
  const { st, v, pos } = X;
  const n = H.counts(st);
  const grey = H.greyCount(st);
  const live = H.remaining(st);
  // the walk: the reduced recipe after every ply of the shown line
  const trail = [];
  try {
    const w = H.start(pos, v.until);
    trail.push(PL.reduce(H.counts(w)));
    for (const a of v.actions) { H.apply(w, a, true); trail.push(PL.reduce(H.counts(w))); }
  } catch { /* */ }
  box.append(miniPlane(trail, live), el('span', { class: 'eyebrow' }, 'Value'));
  const big = el('div', { class: 'big' });
  big.innerHTML = PL.html(n);            // numbers only, from the board
  box.append(big);
  const r = PL.reduce(n);
  const rec = el('div', { class: 'rec' }, `edges ⟨${n.join(', ')}⟩${grey ? ` + ${grey} grey` : ''}`);
  box.append(rec);
  const p = el('p');
  if (st.over) p.append('The game is over.');
  else if (grey) p.append('Grey edges belong to everyone, so the counts are only a guide: there is no single value.');
  else if (live.length === 3 && H.separated(st)) p.append('No colour holds up another, so this is the exact value. By counting, ', colourSpan(H.raceLoser(st)), ' goes out first.');
  else if (live.length === 3) p.append('Colours are stacked, so the counts are only a guide: someone may get to choose who goes out.');
  else p.append('Two left: ', colourSpan(live[0]), ' against ', colourSpan(live[1]), '. That is Conway’s Hackenbush, and its value is a number (see the engine).');
  box.append(p);
  if (!grey) {
    const a = el('a', { class: 'out', href: `/play#e=${encodeURIComponent(`[+${r[0]}, |${r[1]}, −${r[2]}]`)}` }, `its flat sum [+${r[0]}, |${r[1]}, −${r[2]}] in the playground ↗`);
    box.append(a);
  }
}

/** The plane: three arms, each player's losing zone tinted, the walk of the value, the value now. */
function miniPlane(trail, live = 'RGB') {
  const s = svgEl('svg', { viewBox: '-1.15 -1.15 2.3 2.3', class: 'mini', 'aria-hidden': 'true' });
  const dir = (k) => [PL.E[k][0], -PL.E[k][1]];
  H.COLOURS.forEach((c, k) => {
    const [x, y] = dir(k);
    const t = Math.atan2(-y, -x);
    const a1 = t - Math.PI / 3, a2 = t + Math.PI / 3;
    s.append(svgEl('path', { d: `M0 0 L${Math.cos(a1)} ${Math.sin(a1)} A1 1 0 0 1 ${Math.cos(a2)} ${Math.sin(a2)} Z`, fill: COL[c], 'fill-opacity': live.includes(c) ? 0.07 : 0.02 }));
    s.append(svgEl('line', { x1: 0, y1: 0, x2: x, y2: y, stroke: COL[c], 'stroke-width': 0.03 }));
  });
  const pts = trail.map((v) => { const [x, y] = PL.xy(v); return [x, -y]; });
  const far = Math.max(1, ...pts.map(([x, y]) => Math.hypot(x, y)));
  const k = Math.min(0.24, 0.92 / far);
  if (pts.length > 1) {
    s.append(svgEl('polyline', { points: pts.map(([x, y]) => `${x * k},${y * k}`).join(' '), fill: 'none', stroke: INK, 'stroke-opacity': 0.35, 'stroke-width': 0.022, 'stroke-linejoin': 'round' }));
  }
  const [x, y] = pts.at(-1) || [0, 0];
  s.append(svgEl('rect', { x: x * k - 0.06, y: y * k - 0.06, width: 0.12, height: 0.12, fill: INK, transform: `rotate(45 ${x * k} ${y * k})` }));
  return s;
}

// ------------------------------------------------------------------ engine
function engineAllowed() {
  // Fairness: the three players do not get the solver during their own live game.
  if (!S.eng.on || S.edit) return false;
  if (isLive() && mySeat() >= 0) return false;
  return true;
}
const lineKey = (v) => `${v.code}|${v.until}|${v.actions.join(',')}`;

function renderEngine(X) {
  const box = $('hb-engine');
  const playerLocked = isLive() && mySeat() >= 0;
  const allowed = engineAllowed() && X && !X.st.over;
  box.hidden = !allowed && !playerLocked;
  box.replaceChildren(el('span', { class: 'eyebrow' }, 'Engine'));
  if (playerLocked) { box.append(el('p', { class: 'note' }, 'Off for players during a game. It comes back when the game ends.')); return; }
  if (!allowed) return;
  const key = lineKey(X.v);
  if (S.eng.key !== key) {
    S.eng.key = key;
    S.eng.result = null;
    boardEngine({ op: 'analyse', code: X.v.code, actions: X.v.actions, until: X.v.until }).then((d) => {
      if (S.eng.key !== key) return;
      S.eng.result = d.result || { error: d.error };
      const Y = shownState();
      renderEngine(Y);
      drawMarks(Y);
    });
  }
  const R = S.eng.result;
  if (!R) { box.append(el('p', { class: 'note' }, 'Solving…')); return; }
  if (R.error) { box.append(el('p', { class: 'note' }, R.error)); return; }
  const dl = el('dl');
  const set = (list) => { const f = document.createDocumentFragment(); list.forEach((c, k) => { if (k) f.append(', '); f.append(colourSpan(c)); }); return f; };
  // the result with best play
  const res = el('dd');
  if (!R.orders) res.append('too large to solve yet');
  else if (R.until === 'first') {
    const firsts = [...new Set(R.orders.map((s) => s.at(-1)))];
    res.append(set(firsts), firsts.length > 1 ? ' — someone else decides which' : ' is out first');
  } else {
    const ul = el('ul', { class: 'orders' });
    for (const o of R.orders.slice(0, 4)) {
      const li = el('li');
      [...o].forEach((c, k) => { if (k) li.append(' · '); li.append(colourSpan(c), ` ${PLACE[k]}`); });
      ul.append(li);
    }
    if (R.orders.length > 4) ul.append(el('li', { class: 'soft' }, `and ${R.orders.length - 4} more`));
    res.append(ul);
    if (R.orders.length > 1) res.append(el('div', { class: 'soft' }, 'more than one: somebody indifferent chooses for the others'));
  }
  dl.append(el('dt', {}, R.until === 'first' ? 'First out' : 'With best play'), res);
  if (R.sure) {
    const dd = el('dd');
    Object.entries(R.sure).forEach(([c, x], k) => { if (k) dd.append(' · '); dd.append(colourSpan(c), ` ${x}`); });
    dl.append(el('dt', {}, 'Points they’re sure of'), dd);
  }
  if (R.conway !== undefined) {
    const dd = el('dd');
    if (!R.conway) dd.append(R.grey ? 'not a number: grey edges' : 'too large to solve yet');
    else {
      const { left, right, value } = R.conway;
      dd.append(`${fraction(value)} `);
      if (value > 0) dd.append('(', colourSpan(left), ' wins whoever starts)');
      else if (value < 0) dd.append('(', colourSpan(right), ' wins whoever starts)');
      else dd.append('(the player to move loses: ', colourSpan(R.turn), ')');
    }
    dl.append(el('dt', {}, 'Conway value'), dd);
  }
  box.append(dl);
  if (R.nextOut || R.safe) {
    const more = el('details');
    more.append(el('summary', {}, 'More'));
    const d2 = el('dl');
    if (R.nextOut) { const dd = el('dd'); dd.append(set(R.nextOut)); d2.append(el('dt', {}, 'Could go out next'), dd); }
    if (R.safe) {
      const safe = Object.entries(R.safe).filter(([, x]) => x).map(([c]) => c);
      const dd = el('dd');
      if (Object.values(R.safe).some((x) => x === null)) dd.append('too large');
      else if (safe.length) dd.append(set(safe)); else dd.append('nobody');
      d2.append(el('dt', {}, 'Safe against the other two'), dd);
    }
    more.append(d2, el('p', { class: 'note' }, 'The model: each player maximises the points they can be sure of; when several cuts are equally sure, any may be played.'));
    box.append(more);
  }
  box.append(el('div', { class: 'legend' }, 'On the board: ● keeps the mover’s sure points, ◆ the only cut that does, ○ throws points away.'));
}

// ------------------------------------------------------------------ board drawing
function drawBoard(X) {
  const svg = $('hb-board');
  if (S.edit) { drawEditor(); return; }
  if (!X) { svg.replaceChildren(); S.board = { key: null, b: null, st: null, line: null }; return; }
  const key = X.v.code;
  if (S.board.key !== key || !S.board.b) {
    S.board.key = key;
    S.board.b = drawTree(svg, X.pos, { hit: true, width: 0.07, onEdge: clickEdge, onHover: setHover });
    S.board.line = null;
  }
  // animate a fall only when the line grew by one move; stepping around shows the last fall as a ghost
  const line = X.v.actions.join(',');
  const grew = S.board.line !== null && line.startsWith(S.board.line) && X.v.actions.length === (S.board.line ? S.board.line.split(',').length : 0) + 1;
  S.board.line = line;
  S.board.st = X.st;
  const fell = lastFell(X.pos, X.v.actions, X.v.until);
  S.board.b.render(X.st, { fell, animate: grew, preview: hoverSet(X.st), cuttable: (i) => canInteract(X.st, i) });
  drawOverlay();
  drawMarks(X);
}

function hoverSet(st) {
  if (S.hover === null || !st || !canInteract(st, S.hover)) return null;
  return new Set(S.board.b.sub[S.hover]);
}

function setHover(e) {
  if (S.edit) return;
  S.hover = e;
  const st = S.board.st;
  if (st) S.board.b.render(st, { fell: null, animate: false, preview: hoverSet(st), cuttable: (i) => canInteract(st, i) });
  const v = shown();
  if (v?.analysis && !isLive()) {
    const now = Date.now();
    if (now - S.lastHoverSent > 90 || e === null) { S.lastHoverSent = now; send({ type: 'hover', e }); }
  }
}

function drawOverlay() {
  const layer = S.board.b?.overlay;
  if (!layer || S.edit) return;
  layer.replaceChildren();
  for (const [, o] of S.others) {
    const e = S.board.b.els[o.e];
    if (!e || !S.board.st?.alive[o.e]) continue;
    const [x, y] = e.mid;
    layer.append(svgEl('circle', { cx: x, cy: y, r: 0.17, fill: 'none', stroke: GOLD, 'stroke-width': 0.03 }));
    const t = svgEl('text', { x: x + 0.22, y: y - 0.16, 'font-size': 0.22, fill: SOFT, 'font-family': 'Pagella, Palatino, serif', 'font-style': 'italic' });
    t.textContent = o.name;
    layer.append(t);
  }
}

function drawMarks(X) {
  const layer = S.board.b?.marks;
  if (!layer || S.edit) return;
  layer.replaceChildren();
  const R = S.eng.result;
  if (!X || !R || !R.cuts || !engineAllowed() || S.eng.key !== lineKey(X.v)) return;
  for (const c of R.cuts) {
    if (!c.verdict) continue;
    const [x, y] = S.board.b.els[c.e].mid;
    const r = 0.085;
    if (c.verdict === 'only') layer.append(svgEl('rect', { x: x - r, y: y - r, width: 2 * r, height: 2 * r, fill: INK, transform: `rotate(45 ${x} ${y})` }));
    else if (c.verdict === 'best') layer.append(svgEl('circle', { cx: x, cy: y, r, fill: INK }));
    else layer.append(svgEl('circle', { cx: x, cy: y, r, fill: '#fff', stroke: INK, 'stroke-width': 0.025 }));
  }
}

function clickEdge(e) {
  if (S.edit) return;
  const X = shownState();
  if (!X || !canInteract(X.st, e)) return;
  if (X.v.analysis) send({ type: 'an', op: 'act', a: e, ply: X.v.cursor });
  else if (send({ type: 'cut', e, ply: X.v.actions.length })) { S.cutSent = X.v.actions.length; render(); }
}

// ------------------------------------------------------------------ the position editor
function wireEditor() {
  const bar = $('hb-editbar');
  bar.querySelectorAll('.seg[data-ed]').forEach((seg) => {
    const key = seg.dataset.ed;
    const btns = [...seg.querySelectorAll('button')];
    btns.forEach((b) => b.addEventListener('click', () => { if (!S.edit) return; S.edit[key] = b.dataset.v; syncEditBar(); }));
  });
  bar.querySelector('[data-ed="sym"]').addEventListener('click', () => editDo((p) => H.symmetrise(p, S.edit.arm)));
  bar.querySelector('[data-ed="clear"]').addEventListener('click', () => editDo(() => ({ par: [], col: '', arm: [] })));
  bar.querySelector('[data-ed="cancel"]').addEventListener('click', () => { S.edit = null; S.board.key = null; render(); });
  bar.querySelector('[data-ed="use"]').addEventListener('click', useEdit);
  const stalks = bar.querySelector('[data-ed="stalks"]');
  stalks.addEventListener('keydown', (e) => {
    if (e.key !== 'Enter') return;
    const v = stalks.value.replace(/[⟨⟩<>\s]/g, '').split(',').map(Number);
    if (v.length !== 3 || !v.every((x) => Number.isInteger(x) && x >= 0 && x <= 30) || !v.some(Boolean)) { toast('Write three counts, like ⟨3,1,0⟩.'); return; }
    editDo(() => H.stalks(v));
  });
  $('hb-board').addEventListener('click', (ev) => {
    if (!S.edit || ev.target.classList.contains('hb-hit')) return;
    // a click away from any edge grows a new root on the nearest arm
    const svg = $('hb-board');
    const pt = svg.createSVGPoint(); pt.x = ev.clientX; pt.y = ev.clientY;
    const m = svg.getScreenCTM(); if (!m) return;
    const { x, y } = pt.matrixTransform(m.inverse());
    const ang = (Math.atan2(-y, x) * 180) / Math.PI;
    const arm = [0, 1, 2].reduce((best, k) => (angDist(ang, H.ARM_DEG[k]) < angDist(ang, H.ARM_DEG[best]) ? k : best), 0);
    if (S.edit.tool === 'grow') { S.edit.arm = arm; editDo((p) => H.grow(p, -1, S.edit.colour, arm)); }
  });
}
const angDist = (a, b) => { const d = Math.abs(((a - b) % 360 + 540) % 360 - 180); return d; };

function startEdit() {
  const A = S.state?.analysis;
  if (!A || isLive()) return;
  S.edit = { pos: H.decode(A.code), colour: 'R', tool: 'grow', arm: 0, undo: [] };
  render();
  syncEditBar();
}

function syncEditBar() {
  const bar = $('hb-editbar');
  bar.querySelectorAll('.seg[data-ed]').forEach((seg) => seg.querySelectorAll('button').forEach((b) => {
    b.setAttribute('role', 'radio');
    b.setAttribute('aria-checked', String(S.edit?.[seg.dataset.ed] === b.dataset.v));
  }));
}

function editDo(f) {
  if (!S.edit) return;
  const next = f(S.edit.pos);
  if (!next || next.par.length > H.MAX_EDGES) { toast(`At most ${H.MAX_EDGES} edges.`); return; }
  S.edit.undo.push(S.edit.pos);
  S.edit.pos = next;
  render();
}

function drawEditor() {
  const svg = $('hb-board');
  const pos = S.edit.pos;
  const b = drawTree(svg, pos, { hit: true, width: 0.07, minSpan: 6, onEdge: (i) => {
    S.edit.arm = pos.arm[i];
    if (S.edit.tool === 'cut') editDo((p) => H.prune(p, i));
    else editDo((p) => H.grow(p, i, S.edit.colour));
  } });
  b.els.forEach((e) => { if (e.hit) e.hit.style.cursor = S.edit.tool === 'cut' ? 'not-allowed' : 'copy'; });
  // faint guides for the three arms, where a click grows a new root
  H.ARM_DEG.forEach((d, k) => {
    const t = (d * Math.PI) / 180;
    svg.insertBefore(svgEl('line', { x1: 0, y1: 0, x2: 2.4 * Math.cos(t), y2: -2.4 * Math.sin(t), stroke: COL['RGB'[k]], 'stroke-opacity': 0.18, 'stroke-width': 0.02, 'stroke-dasharray': '0.06 0.08' }), svg.firstChild);
  });
  svg.style.cursor = S.edit.tool === 'grow' ? 'copy' : 'default';
  S.board.key = null;
}

function editStatus() {
  const pos = S.edit.pos;
  const f = document.createDocumentFragment();
  f.append(el('b', {}, 'Editing. '));
  f.append(S.edit.tool === 'grow' ? 'Click an edge to grow on its tip, or near an arm to start a new branch.' : 'Click an edge to remove it and everything above it.');
  f.append(el('span', { class: 'soft' }, ` · ${pos.par.length} edges${pos.par.length && H.isSymmetric(pos) ? ' · symmetric' : ''}`));
  return f;
}

function valueOfEdit(box) {
  const pos = S.edit.pos;
  const st = { alive: pos.par.map(() => true), pos };
  const n = H.counts(st);
  box.append(el('span', { class: 'eyebrow' }, 'Position'));
  const big = el('div', { class: 'big' });
  big.innerHTML = PL.html(n);
  box.append(big, el('div', { class: 'rec' }, `edges ⟨${n.join(', ')}⟩${H.greyCount(st) ? ` + ${H.greyCount(st)} grey` : ''}`));
  box.append(el('p', { class: 'note' }, pos.par.length && H.isSymmetric(pos)
    ? 'Symmetric: it looks the same to all three players, so it is fair over a three-game match.'
    : 'Not symmetric: fine for analysis; in a match, the colours will not be on an equal footing. “symmetrise” copies one arm round.'));
}

function useEdit() {
  const pos = S.edit.pos;
  if (!pos.par.length || !H.validate(pos)) { toast('The position needs at least one edge.'); return; }
  const code = H.encode(pos);
  send({ type: 'an', op: 'load', code, actions: [], until: S.state.analysis.until });
  S.edit = null;
  S.board.key = null;
}

// ------------------------------------------------------------------ moves, review, chat, people
function renderMoves(X) {
  const list = $('hb-moves');
  list.replaceChildren();
  $('hb-review-sum').textContent = '';
  if (!X || S.edit) return;
  const { v, pos } = X;
  const names = H.edgeNames(pos);
  const forfeits = v.code === S.state.match?.code ? S.state.match.games.at(-1)?.forfeits || S.state.game?.forfeits || {} : {};
  const marks = S.review.key && S.review.key === `${v.code}|${v.until}|${v.all.join(',')}` ? S.review.marks : null;
  let st;
  try { st = H.start(pos, v.until); } catch { return; }
  const tally = { R: [0, 0], G: [0, 0], B: [0, 0] };
  v.all.forEach((a, i) => {
    const li = el('li');
    const before = [...st.out];
    const mover = st.turn;
    if (typeof a === 'number') {
      const fell = H.apply(st, a, true);
      if (fell === null) return;
      li.append(colourSpan(mover), ` ${names[a]}${fell.length > 1 ? ` (${fell.length} fall)` : ''}`);
      const mk = marks?.[i];
      if (mk && mk.drop > 0) { li.append(el('span', { class: `mk q${Math.min(2, mk.drop)}`, title: `${H.NAME[mk.mover]} could be sure of ${mk.before} point${mk.before === 1 ? '' : 's'}; after this, ${mk.after}` }, mk.drop >= 2 ? '??' : '?')); tally[mk.mover][Math.min(2, mk.drop) - 1]++; }
      else if (mk && mk.only) li.append(el('span', { class: 'mk ok', title: 'the only cut that kept its points' }, '!'));
    } else if (a === 'p') { H.apply(st, a, true); li.append(colourSpan(mover), ' passes'); }
    else {
      H.apply(st, a, true);
      const why = { resign: 'resigns', time: 'runs out of time', abandon: 'left the game' }[forfeits[a[1]]] || 'leaves';
      li.append(colourSpan(a[1]), ` ${why}`);
    }
    for (const c of st.out.filter((c) => !before.includes(c) && `x${c}` !== a)) li.append(' · ', colourSpan(c), ' is out');
    if (v.analysis) {
      li.classList.add('can');
      if (i === v.cursor - 1) li.classList.add('here');
      li.addEventListener('click', () => { if (!isLive()) send({ type: 'an', op: 'goto', ply: i + 1 }); });
    }
    list.append(li);
  });
  if (marks) {
    const parts = Object.entries(tally).filter(([, [a, b]]) => a + b).map(([c, [a, b]]) => `${H.NAME[c]} ${a ? `${a}?` : ''}${a && b ? ' ' : ''}${b ? `${b}??` : ''}`);
    $('hb-review-sum').textContent = parts.length ? `review: ${parts.join(', ')}` : 'review: no points thrown away';
  } else if (S.review.busy) $('hb-review-sum').textContent = 'reviewing…';
  const here = list.querySelector('.here') || list.lastElementChild;
  if (here) here.scrollIntoView({ block: 'nearest' });
}

async function runReview() {
  const A = S.state?.analysis;
  if (!A || S.review.busy) return;
  const key = `${A.code}|${A.until || 'last'}|${A.actions.join(',')}`;
  if (S.review.key === key) { S.review = { key: null, marks: null, busy: false }; render(); return; }
  S.review.busy = true;
  render();
  const d = await boardEngine({ op: 'review', code: A.code, actions: A.actions, until: A.until || 'last' });
  S.review = { key, marks: d.result || null, busy: false };
  if (d.error) toast(d.error);
  render();
}

function renderPeople() {
  const p = S.state.people || [];
  $('hb-people').textContent = `· ${p.length} here`;
  $('hb-people').title = p.map((x) => x.name).join(', ');
  const off = isLive() && mySeat() < 0 && S.state.kind === 'game';
  $('hb-chatin').disabled = off;
  $('hb-chatin').placeholder = off ? 'only the players chat during a game' : 'say something';
}

function chatLine(m) {
  const li = el('li');
  const who = el('b', {}, `${m.name}: `);
  if (m.colour) who.style.color = COL[m.colour];
  li.append(who, m.text);
  appendChat(li);
  if (document.hidden && S.room) document.title = `● ${m.name} · ${baseTitle}`;
}

function sysLine(text) { appendChat(el('li', { class: 'sys' }, text)); }

function appendChat(li) {
  const log = $('hb-chatlog');
  log.append(li);
  while (log.children.length > 150) log.firstChild.remove();
  log.scrollTop = log.scrollHeight;
}

let toastT = null;
function toast(text) {
  if (S.room) { sysLine(text); return; }
  let t = document.querySelector('.hb-toast');
  if (!t) { t = el('div', { class: 'hb-toast', role: 'status' }); document.body.append(t); }
  t.textContent = text;
  t.classList.add('show');
  clearTimeout(toastT);
  toastT = setTimeout(() => t.classList.remove('show'), 2600);
}

// ------------------------------------------------------------------ analysis tools, files, keys
function analysisTool(op) {
  const A = S.state?.analysis;
  if (!A || isLive()) return;
  if (op === 'first') send({ type: 'an', op: 'goto', ply: 0 });
  if (op === 'prev') send({ type: 'an', op: 'goto', ply: A.cursor - 1 });
  if (op === 'next') send({ type: 'an', op: 'goto', ply: A.cursor + 1 });
  if (op === 'last') send({ type: 'an', op: 'goto', ply: A.actions.length });
  if (op === 'pass') send({ type: 'an', op: 'act', a: 'p', ply: A.cursor });
  if (op === 'new') send({ type: 'an', op: 'new' });
  if (op === 'rules') send({ type: 'an', op: 'rules', until: (A.until || 'last') === 'last' ? 'first' : 'last' });
  if (op === 'engine') { S.eng.on = !S.eng.on; store.set('hb-engine', S.eng.on ? '1' : '0'); render(); }
  if (op === 'review') runReview();
  if (op === 'edit') startEdit();
  if (op === 'play') {
    if (S.state.settings?.code === A.code) send({ type: 'settings', settings: { code: null } });
    else send({ type: 'settings', settings: { code: A.code } });
  }
  if (op === 'link') {
    const q = new URLSearchParams({ an: A.code });
    if (A.actions.length) q.set('m', A.actions.join(','));
    if ((A.until || 'last') !== 'last') q.set('u', A.until);
    if (A.cursor !== A.actions.length) q.set('c', String(A.cursor));
    copy(`${location.origin}/hackenbush#${q}`, document.querySelector('[data-an="link"]'), 'copied');
  }
}

function exportRecord() {
  const s = S.state;
  if (!s) return;
  const v = shown();
  let players = null, result = null, forfeits = null;
  // a finished or live game: name the colours
  const g = !v.analysis ? { colours: Object.fromEntries([0, 1, 2].map((i) => [i, s.seats[i]?.colour])) }
    : s.match?.games?.find((x) => x.actions.join() === v.all.join() && v.code === s.match.code);
  if (g && s.match) {
    players = {};
    for (const i of [0, 1, 2]) if (g.colours[i] && s.seats[i]) players[g.colours[i]] = s.seats[i].name;
    if (g.ranking) result = g.ranking.map((i) => g.colours[i]);
    forfeits = g.forfeits || (!v.analysis ? s.game?.forfeits : null) || null;
  }
  const rec = H.toRecord({ code: v.code, actions: v.all, until: v.until, players, result, forfeits, room: S.room, cursor: v.analysis ? v.cursor : null });
  const blob = new Blob([JSON.stringify(rec, null, 2)], { type: 'application/json' });
  const a = el('a', { href: URL.createObjectURL(blob), download: `hackenbush-${S.room}-${new Date().toISOString().slice(0, 16).replace(/[:T]/g, '-')}.json` });
  document.body.append(a); a.click(); a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 2000);
}

function importText(text) {
  let rec;
  try { rec = H.fromRecord(text); } catch (e) { toast(e.message); return; }
  const load = { code: rec.code, actions: rec.actions, until: rec.until, cursor: rec.cursor };
  if (S.room && S.state) {
    if (isLive()) { toast('The board is locked while a game is live.'); return; }
    S.tab = 'analysis'; S.userTab = true;
    send({ type: 'an', op: 'load', ...load });
  } else {
    store.set('hb-name', myName());
    S.pending = { kind: 'analysis', settings: { ...gameSettings(), code: rec.code, until: rec.until }, unlisted: true };
    S.pendingLoad = load;
    location.hash = `r=${newRoomId()}`;
  }
}

function wireDrop() {
  let depth = 0;
  const drop = $('hb-drop');
  const isFile = (e) => [...(e.dataTransfer?.types || [])].includes('Files');
  window.addEventListener('dragenter', (e) => { if (!isFile(e)) return; depth++; if (S.room) drop.hidden = false; });
  window.addEventListener('dragleave', () => { depth = Math.max(0, depth - 1); if (!depth) drop.hidden = true; });
  window.addEventListener('dragover', (e) => { if (isFile(e)) e.preventDefault(); });
  window.addEventListener('drop', async (e) => {
    if (!isFile(e)) return;
    e.preventDefault();
    depth = 0; drop.hidden = true;
    const f = e.dataTransfer.files?.[0];
    if (f) importText(await f.text());
  });
}

function guardLeave() {
  if (isLive() && mySeat() >= 0) {
    if (!S.leaveArmed) { S.leaveArmed = true; toast('You are in a live game: leaving forfeits after 90 seconds. Press leave again to go.'); setTimeout(() => { S.leaveArmed = false; }, 4000); return true; }
  }
  return false;
}

function onKey(e) {
  if (!S.room || e.target.closest('input, select, textarea') || e.ctrlKey || e.metaKey || e.altKey) return;
  if (S.edit) {
    if (e.key === 'Escape') { S.edit = null; S.board.key = null; render(); }
    else if (e.key === 'z' && S.edit.undo.length) { S.edit.pos = S.edit.undo.pop(); render(); }
    else if ('rgbn'.includes(e.key)) { S.edit.colour = e.key.toUpperCase(); syncEditBar(); }
    else return;
    e.preventDefault();
    return;
  }
  if (e.key === 's') { toggleSound(); e.preventDefault(); return; }
  const A = S.state?.analysis;
  if (!A || isLive() || S.tab !== 'analysis') return;
  const k = { ArrowLeft: 'prev', ArrowRight: 'next', Home: 'first', End: 'last', e: 'engine', v: 'review', b: 'edit', p: 'pass' }[e.key];
  if (!k) return;
  analysisTool(k);
  e.preventDefault();
}

/** The site's shortcut sheet (Base.astro) gets this page's keys. */
function addKeyRows() {
  const tbl = document.querySelector('#keys table');
  if (!tbl) return;
  const rows = [['← →', 'step through the analysis board'], ['Home End', 'start / end of the line'], ['p', 'pass'], ['e', 'engine on / off'], ['v', 'review the line'], ['b', 'edit the position'], ['r g b n', 'colour, while editing'], ['z', 'undo, while editing'], ['s', 'sound on / off']];
  for (const [k, t] of rows) {
    const tr = el('tr');
    const td = el('td');
    k.split(' ').forEach((x, i) => { if (i) td.append(' '); td.append(el('kbd', {}, x)); });
    tr.append(td, el('td', {}, t));
    tbl.append(tr);
  }
}

async function copy(text, button, done = 'copied') {
  try { await navigator.clipboard.writeText(text); } catch { sysLine(text); return; }
  if (button) { const t = button.textContent; button.textContent = done; setTimeout(() => { button.textContent = t; }, 1200); }
}

// ------------------------------------------------------------------ daily puzzle
const PZ = { p: null, pos: null, st: null, board: null, day: null, practice: false, wrong: new Set(), done: false, tries: 0, hover: null };
const utcDay = (t = Date.now()) => new Date(t).toISOString().slice(0, 10);
const ptsPhrase = (n) => (n >= 2 ? 'a win' : n === 1 ? 'at least second place' : 'anything');

async function loadPuzzle(practice) {
  const day = utcDay();
  PZ.practice = practice;
  $('hb-pz-q').textContent = practice ? 'Setting up a practice puzzle…' : 'Setting up today’s puzzle…';
  $('hb-pz-a').textContent = '';
  $('hb-pz-a').className = 'hb-pza';
  const seed = practice ? crypto.getRandomValues(new Uint32Array(1))[0] : daySeed(day);
  const r = await boardEngine({ op: 'puzzle', seed });
  const p = r.result;
  if (!p) { $('hb-pz-q').textContent = 'No puzzle came out of that seed. Try another.'; return; }
  Object.assign(PZ, { p, day, pos: H.decode(p.code), hover: null });
  PZ.st = H.replay(PZ.pos, p.actions, false, p.until);
  let saved = null;
  if (!practice) { try { saved = JSON.parse(store.get('hb-pz2') || 'null'); } catch { /* */ } }
  if (!saved || saved.day !== day) saved = { day, wrong: [], solved: false };
  PZ.wrong = new Set(saved.wrong);
  PZ.done = saved.solved;
  PZ.tries = saved.wrong.length + (saved.solved ? 1 : 0);
  PZ.board = drawTree($('hb-pz-board'), PZ.pos, { hit: true, width: 0.075, minSpan: 4.4, onEdge: pzCut, onHover: (e) => { PZ.hover = e; pzRender(); } });
  $('hb-pz-date').textContent = practice ? 'practice' : day;
  $('hb-pz-today').hidden = !practice;
  const q = new URLSearchParams({ an: p.code, m: p.actions.join(',') });
  $('hb-pz-open').href = `/hackenbush#${q}`;
  pzRender();
  pzText();
  showStreak();
}

function pzCuttable(i) { return !PZ.done && H.canCut(PZ.st, i) && !PZ.wrong.has(i); }

function pzRender(fell = null) {
  if (!PZ.board) return;
  const done = PZ.done;
  const st = done ? H.replay(PZ.pos, [...PZ.p.actions, PZ.p.answer], false, PZ.p.until) : PZ.st;
  const preview = !done && PZ.hover !== null && pzCuttable(PZ.hover) ? new Set(PZ.board.sub[PZ.hover]) : null;
  PZ.board.render(st, { fell, animate: !!fell, preview, cuttable: pzCuttable });
  const layer = PZ.board.marks;
  layer.replaceChildren();
  for (const e of PZ.wrong) {
    const [x, y] = PZ.board.els[e].mid;
    layer.append(svgEl('circle', { cx: x, cy: y, r: 0.09, fill: '#fff', stroke: INK, 'stroke-width': 0.025 }));
  }
}

function pzText() {
  const { p } = PZ;
  const q = $('hb-pz-q');
  q.replaceChildren();
  const n = Object.keys(p.cuts).length;
  q.append(colourSpan(p.turn), ` to move, with ${n} cuts to choose from. Exactly one keeps `, colourSpan(p.turn),
    ` sure of ${ptsPhrase(p.best)}, however the other two play. Which?`);
  if (PZ.done) pzSolvedText();
  else if (PZ.wrong.size) pzWrongText([...PZ.wrong].at(-1));
  $('hb-pz-share').hidden = !PZ.done || PZ.practice;
  $('hb-pz-open').hidden = !PZ.done && PZ.wrong.size === 0;
}

function pzWrongText(e) {
  const a = $('hb-pz-a');
  a.className = 'hb-pza';
  const held = PZ.p.cuts[e] >= 1 ? 'second place' : 'last place';
  a.replaceChildren(`Not that one: after it, the other two can hold `, colourSpan(PZ.p.turn), ` to ${held}. Try another.`);
}

function pzSolvedText() {
  const a = $('hb-pz-a');
  a.className = 'hb-pza good';
  a.textContent = `Yes. ${PZ.tries === 1 ? 'First try. ' : `Found in ${PZ.tries} tries. `}Every other cut lets the other two gang up.`;
}

function pzCut(e) {
  if (!pzCuttable(e)) return;
  if (e === PZ.p.answer) {
    PZ.done = true;
    PZ.tries++;
    const line = [...PZ.p.actions, e];
    pzRender(lastFell(PZ.pos, line, PZ.p.until, false));
    snipAlways();
    if (!PZ.practice) {
      store.set('hb-pz2', JSON.stringify({ day: PZ.day, wrong: [...PZ.wrong], solved: true }));
      const st = (() => { try { return JSON.parse(store.get('hb-pz-streak') || 'null'); } catch { return null; } })() || { last: null, n: 0 };
      if (st.last !== PZ.day) {
        st.n = st.last === utcDay(Date.parse(PZ.day) - 864e5) ? st.n + 1 : 1;
        st.last = PZ.day;
        store.set('hb-pz-streak', JSON.stringify(st));
      }
      showStreak();
    }
  } else {
    PZ.wrong.add(e);
    PZ.tries++;
    if (!PZ.practice) store.set('hb-pz2', JSON.stringify({ day: PZ.day, wrong: [...PZ.wrong], solved: false }));
    pzRender();
  }
  pzText();
}

/** The puzzle's snip plays whatever the room sound setting says: it is a direct response to a click. */
function snipAlways() { const was = S.sound; S.sound = true; snip(); S.sound = was; }

function showStreak() {
  let st = null;
  try { st = JSON.parse(store.get('hb-pz-streak') || 'null'); } catch { /* */ }
  const live = st && (st.last === utcDay() || st.last === utcDay(Date.now() - 864e5));
  $('hb-pz-streak').textContent = live && st.n > 1 ? `${st.n} days in a row` : '';
}

function sharePuzzle() {
  let st = null;
  try { st = JSON.parse(store.get('hb-pz-streak') || 'null'); } catch { /* */ }
  const line = `Three-player Hackenbush, puzzle of ${PZ.day}: ${PZ.tries === 1 ? 'solved first try' : `solved in ${PZ.tries} tries`}${st?.n > 1 ? `, ${st.n} days in a row` : ''}.`;
  copy(`${line}\n${location.origin}/hackenbush#puzzle`, $('hb-pz-share'), 'copied');
}

// ------------------------------------------------------------------ ratings
async function refreshRatings() {
  let d;
  try { d = await (await fetch('/api/hb/ratings?n=30', { headers: { 'x-hb-key': playerKey() } })).json(); } catch { return; }
  const me = $('hb-me');
  me.replaceChildren();
  if (d.me?.games) {
    me.append('You: ', el('b', {}, String(d.me.rating)), ` · ${d.me.games} rated game${d.me.games === 1 ? '' : 's'}`);
    if (d.me.rank) me.append(` · #${d.me.rank}`);
    if (d.me.games < 12) me.append(el('span', { class: 'soft' }, ' (provisional)'));
  } else me.append(el('span', { class: 'note' }, 'You are not rated yet: play a three-game match with a clock and you will start from 1200.'));
  const ol = $('hb-top');
  ol.replaceChildren();
  if (!d.players?.length) { ol.append(el('li', { class: 'note' }, 'Nobody is rated yet. Be the first.')); return; }
  for (const p of d.players) {
    const li = el('li', { class: p.me ? 'me' : '' });
    li.append(el('span', { class: 'soft' }, String(p.rank)), el('span', {}, p.name), el('span', {}, String(p.rating)), el('span', { class: 'soft' }, `${p.games} game${p.games === 1 ? '' : 's'}`));
    ol.append(li);
  }
}
