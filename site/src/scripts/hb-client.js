// The /hackenbush page: lobby, game room and shared analysis board. The server (worker/hb-room.js) is
// authoritative; this file only offers legal cuts (via hb.js, the same rules the server checks) and draws.
// Names and chat are untrusted: they are only ever written with textContent.
import * as H from './hb.js';
import { fraction } from './hb-solve.js';

const COL = { R: '#E5262D', G: '#12A150', B: '#1F5FFF' };
const INK = '#111113', SOFT = '#8a8a93', FAINT = '#e4e4e7', GOLD = '#C79300';
const NS = 'http://www.w3.org/2000/svg';
const $ = (id) => document.getElementById(id);
const el = (tag, attrs = {}, text = null) => {
  const n = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') n.className = v; else if (k.startsWith('on')) n.addEventListener(k.slice(2), v); else n.setAttribute(k, v);
  }
  if (text !== null) n.textContent = text;
  return n;
};
const svg = (tag, attrs = {}) => {
  const n = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, v);
  return n;
};
const store = {
  get: (k, d = null) => { try { return localStorage.getItem(k) ?? d; } catch { return d; } },
  set: (k, v) => { try { localStorage.setItem(k, v); } catch { /* private mode */ } },
};
const colourSpan = (c, text = H.NAME[c]) => el('span', { class: { R: 'r', G: 'g', B: 'b' }[c] }, text);

// ------------------------------------------------------------------ state
const S = {
  room: null, ws: null, retry: 0, closedOnPurpose: false,
  role: null, token: null, myId: null,
  state: null, skew: 0,
  tab: 'analysis', engineOn: true, userTab: false,
  hover: null, others: new Map(), lastHoverSent: 0,
  board: { code: null, tips: null, sub: null, els: [] },
  eng: { worker: null, key: null, result: null, seq: 0 },
  resignArmed: false, loading: false,
};

const mySeat = () => (/^[012]$/.test(S.role) ? Number(S.role) : -1);
const myColour = () => (mySeat() >= 0 ? S.state?.seats?.[mySeat()]?.colour : null);
const isLive = () => S.state?.phase === 'live';

// ------------------------------------------------------------------ lobby
export function boot() {
  const name = $('hb-name');
  name.value = store.get('hb-name') || '';
  name.addEventListener('change', () => store.set('hb-name', name.value.trim()));
  $('hb-create').addEventListener('click', () => create('game'));
  $('hb-analyse').addEventListener('click', () => create('analysis'));
  $('hb-join').addEventListener('click', () => joinTyped());
  $('hb-code').addEventListener('keydown', (e) => { if (e.key === 'Enter') joinTyped(); });
  $('hb-leave').addEventListener('click', () => { location.hash = ''; });
  $('hb-copylink').addEventListener('click', () => copy(`${location.origin}/hackenbush#r=${S.room}`, $('hb-copylink')));
  document.querySelectorAll('.hb-tabs button').forEach((b) => b.addEventListener('click', () => {
    if (b.disabled) return;
    S.tab = b.dataset.view; S.userTab = true; render();
  }));
  document.querySelectorAll('#hb-antools button').forEach((b) => b.addEventListener('click', () => analysisTool(b.dataset.an)));
  $('hb-chatin').addEventListener('keydown', (e) => {
    if (e.key !== 'Enter') return;
    const text = e.target.value.trim();
    if (text) send({ type: 'chat', text });
    e.target.value = '';
  });
  document.addEventListener('keydown', onKey);
  window.addEventListener('hashchange', route);
  setInterval(tick, 250);
  route();
}

function myName() {
  const v = $('hb-name').value.trim() || store.get('hb-name') || '';
  return v || 'guest';
}

const newRoomId = () => [...crypto.getRandomValues(new Uint8Array(6))].map((b) => 'abcdefghjkmnpqrstuvwxyz23456789'[b % 31]).join('');

function create(kind) {
  store.set('hb-name', myName());
  const settings = { size: Number($('hb-size').value), clock: $('hb-clock').value, games: Number($('hb-games').value) };
  S.pending = { kind, settings, unlisted: $('hb-private').checked };
  location.hash = `r=${newRoomId()}`;
}

function joinTyped() {
  const raw = $('hb-code').value.trim();
  const m = raw.match(/r=([a-z0-9_-]+)/i) || raw.match(/^([a-z0-9_-]{3,40})$/i);
  if (m) { store.set('hb-name', myName()); location.hash = `r=${m[1].toLowerCase()}`; }
}

function route() {
  const m = location.hash.match(/r=([a-z0-9_-]+)/i);
  if (m) openRoom(m[1].toLowerCase());
  else showLobby();
}

let lobbyTimer = null;
function showLobby() {
  closeSocket();
  S.room = null;
  $('lobby').hidden = false;
  $('room').hidden = true;
  document.body.classList.remove('hb-in-room');
  refreshLobby();
  clearInterval(lobbyTimer);
  lobbyTimer = setInterval(refreshLobby, 5000);
}

async function refreshLobby() {
  if (S.room) return;
  const box = $('hb-rooms');
  let rooms = [];
  try { rooms = (await (await fetch('/api/hb/lobby')).json()).rooms || []; } catch { /* offline */ }
  box.replaceChildren();
  if (!rooms.length) { box.append(el('p', { class: 'note' }, 'No open rooms. Make one, and send the link to two friends.')); return; }
  for (const r of rooms) {
    const card = el('div', { class: 'card', role: 'button', tabindex: '0' });
    card.append(el('span', { class: 'eyebrow' }, r.kind === 'analysis' ? 'analysis board' : 'game room'));
    card.append(el('div', {}, r.host));
    if (r.kind === 'game') {
      const seats = el('span', { class: 'seats', title: `${r.seated} of 3 seats taken` });
      for (let i = 0; i < 3; i++) seats.append(el('i', { class: i < r.seated ? 'on' : '' }));
      card.append(seats);
      card.append(el('small', { class: 'note' }, `${r.size * 3} edges · ${r.clock === 'none' ? 'no clock' : r.clock} · ${r.games === 3 ? '3-game match' : '1 game'}`));
    } else {
      card.append(el('small', { class: 'note' }, `${r.present} here`));
    }
    const go = () => { store.set('hb-name', myName()); location.hash = `r=${r.room}`; };
    card.addEventListener('click', go);
    card.addEventListener('keydown', (e) => { if (e.key === 'Enter') go(); });
    box.append(card);
  }
}

// ------------------------------------------------------------------ socket
function openRoom(room) {
  if (S.room === room && S.ws) return;
  closeSocket();
  clearInterval(lobbyTimer);
  Object.assign(S, { room, state: null, role: null, token: null, tab: 'analysis', userTab: false, others: new Map(), board: { code: null, els: [] } });
  $('lobby').hidden = true;
  $('room').hidden = false;
  document.body.classList.add('hb-in-room');
  $('hb-roomname').textContent = `room ${room}`;
  $('hb-chatlog').replaceChildren();
  status('Connecting…');
  connect();
}

function connect() {
  const p = new URLSearchParams({ room: S.room, name: myName() });
  const token = store.get(`hb-tok-${S.room}`);
  if (token) p.set('token', token);
  if (S.pending) {
    p.set('kind', S.pending.kind);
    p.set('settings', JSON.stringify(S.pending.settings));
    if (S.pending.unlisted) p.set('unlisted', '1');
  }
  const ws = new WebSocket(`${location.protocol === 'https:' ? 'wss' : 'ws'}://${location.host}/hb/ws?${p}`);
  S.ws = ws;
  S.closedOnPurpose = false;
  ws.onmessage = (ev) => { if (S.ws === ws) onMessage(JSON.parse(ev.data)); };
  ws.onopen = () => { S.retry = 0; };
  ws.onclose = (ev) => {
    if (S.ws !== ws || S.closedOnPurpose) return;
    S.ws = null;
    if (ev.code === 4000) return status('This seat was opened in another tab.');
    if (ev.code === 4002) return status('This room has expired. Leave to make a new one.');
    S.retry = Math.min(S.retry + 1, 6);
    status('Reconnecting…');
    setTimeout(() => { if (S.room && !S.ws) connect(); }, 400 * 2 ** S.retry);
  };
}

function closeSocket() {
  if (S.ws) { S.closedOnPurpose = true; try { S.ws.close(1000); } catch { /* closed */ } }
  S.ws = null;
}

const send = (m) => { if (S.ws && S.ws.readyState === 1) S.ws.send(JSON.stringify(m)); };

function onMessage(m) {
  if (m.type === 'welcome') {
    S.pending = null;
    S.role = m.role; S.token = m.token; S.myId = m.id;
    if (m.token) store.set(`hb-tok-${S.room}`, m.token);
    setState(m.state);
  } else if (m.type === 'state') setState(m.state);
  else if (m.type === 'chat') chatLine(m);
  else if (m.type === 'hover') {
    if (m.e === null) S.others.delete(m.id); else S.others.set(m.id, { name: m.name, e: m.e, at: Date.now() });
    drawOverlay();
  } else if (m.type === 'error') sysLine(m.msg);
  else if (m.type === 'expired') status('This room has expired.');
}

function setState(state) {
  const before = S.state;
  S.state = state;
  S.skew = state.now - Date.now();
  // Follow the game: a live game takes the board; when it ends, the shared analysis board holds it.
  if (state.phase === 'live') S.tab = 'game';
  else if (!S.userTab || before?.phase === 'live' || !state.game) S.tab = 'analysis';
  if (before?.phase === 'live' && state.phase !== 'live' && state.game) announceEnd(state);
  S.resignArmed = false;
  render();
}

// ------------------------------------------------------------------ what the board shows
function shown() {
  const s = S.state;
  if (!s) return null;
  if (S.tab === 'game' && s.game && s.match) {
    return { code: s.match.code, actions: s.game.actions, analysis: false, all: s.game.actions, cursor: s.game.actions.length };
  }
  const A = s.analysis;
  return { code: A.code, actions: A.actions.slice(0, A.cursor), analysis: true, all: A.actions, cursor: A.cursor };
}

function shownState() {
  const v = shown();
  if (!v) return null;
  const pos = H.decode(v.code);
  try { return { v, pos, st: H.replay(pos, v.actions, true) }; } catch { return null; }
}

function canInteract(st, e) {
  if (!st || st.over || !st.alive[e] || st.pos.col[e] !== st.turn) return false;
  const v = shown();
  if (v.analysis) return !isLive();
  return isLive() && myColour() === st.turn;
}

// ------------------------------------------------------------------ render
function render() {
  if (!S.state) return;
  const s = S.state;
  document.querySelectorAll('.hb-tabs button').forEach((b) => {
    const on = b.dataset.view === S.tab;
    b.setAttribute('aria-selected', on);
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
  $('hb-antools').hidden = !(X && X.v.analysis);
  if (X && X.v.analysis) $('hb-ply').textContent = `ply ${X.v.cursor} / ${X.v.all.length}`;
  document.querySelector('[data-an="engine"]')?.classList.toggle('on', S.engineOn);
}

function status(text) { $('hb-status').textContent = text; }

function renderStatus(X) {
  const s = S.state, box = $('hb-status');
  box.replaceChildren();
  if (!X) return;
  const { st, v } = X;
  if (!v.analysis) {
    if (st.over) return box.append(...resultLine(s.game.ranking));
    const mine = myColour() === st.turn;
    box.append(mine ? el('b', {}, 'Your move: ') : '', colourSpan(st.turn), mine ? ' — cut one of your edges' : ' to move');
    return;
  }
  if (s.kind === 'game' && s.phase === 'waiting') {
    const n = s.seats.filter(Boolean).length;
    box.append(n < 3 ? `Waiting for players: ${n} of 3. Meanwhile the board is yours to explore.` : 'Everyone is here. Ready up to start.');
    return;
  }
  if (st.over) { box.append('Game over: ', ...st.out.length ? [colourSpan(H.ranking(st)[0]), ' is last standing'] : []); return; }
  box.append(colourSpan(st.turn), ' to move', s.analysis.by ? ` · last change by ${s.analysis.by}` : '');
}

function resultLine(ranking) {
  const s = S.state;
  const out = [];
  ranking.forEach((seat, place) => {
    const c = s.match.games.at(-1)?.colours?.[seat] || s.seats[seat]?.colour;
    if (place) out.push(place === 1 ? ' · second: ' : ' · third: ');
    else out.push('Winner: ');
    out.push(colourSpan(c, s.seats[seat]?.name || H.NAME[c]));
  });
  return out;
}

function announceEnd(s) {
  const g = s.match?.games?.at(-1);
  if (!g) return;
  const names = g.ranking.map((seat) => s.seats[seat]?.name || '?');
  sysLine(`Game ${s.match.games.length} over: ${names[0]} wins, ${names[1]} second, ${names[2]} third. It is on the analysis board now.`);
}

function fmtClock(ms) {
  if (ms === null || ms === undefined) return '';
  const t = Math.max(0, Math.ceil(ms / 1000));
  return `${Math.floor(t / 60)}:${String(t % 60).padStart(2, '0')}`;
}

function clockOf(colour) {
  const g = S.state?.game;
  if (!g?.clock) return null;
  let ms = g.clock[colour];
  if (isLive()) {
    const st = shownTurn();
    if (st === colour) ms -= Date.now() + S.skew - g.turnAt;
  }
  return ms;
}

function shownTurn() {
  const s = S.state;
  if (!s?.game || !s.match) return null;
  try { return H.replay(H.decode(s.match.code), s.game.actions).turn; } catch { return null; }
}

function renderPlayers() {
  const s = S.state, box = $('hb-players');
  box.replaceChildren();
  if (s.kind === 'analysis') {
    box.append(el('span', { class: 'eyebrow' }, 'Analysis board'));
    box.append(el('p', { class: 'note' }, 'Everyone here can cut, step through and load positions. Moves follow the turn order; “pass” hands the move on.'));
    return;
  }
  const head = el('span', { class: 'eyebrow' }, s.match ? `Game ${Math.min(s.match.gameNo + 1, s.match.total)} of ${s.match.total}` : 'Players');
  box.append(head);
  const order = [0, 1, 2];
  if (s.match) order.sort((a, b) => 'RGB'.indexOf(s.seats[a]?.colour) - 'RGB'.indexOf(s.seats[b]?.colour));
  let outs = [];
  if (s.game && s.match) { try { outs = H.replay(H.decode(s.match.code), s.game.actions).out; } catch { /* */ } }
  const turn = isLive() ? shownTurn() : null;
  for (const i of order) {
    const seat = s.seats[i];
    const c = seat?.colour;
    const row = el('div', { class: 'hb-seat' });
    if (!seat) row.classList.add('off');
    else if (!seat.online) row.classList.add('off');
    if (c && outs.includes(c) && s.game) row.classList.add('out');
    if (c && c === turn) row.classList.add('turn');
    const sw = el('span', { class: 'sw' });
    if (c) sw.style.background = COL[c];
    const nm = el('span', { class: 'nm' });
    nm.append(seat ? seat.name : 'empty seat');
    if (i === mySeat()) nm.append(el('small', {}, ' (you)'));
    if (seat && i === s.host) nm.append(el('small', {}, ' host'));
    if (seat && !seat.online) nm.append(el('small', {}, ' away'));
    const clk = el('span', { class: 'clk', 'data-colour': c || '' });
    if (!isLive()) clk.textContent = seat?.ready ? 'ready' : '';
    else { const ms = clockOf(c); clk.textContent = fmtClock(ms); if (ms !== null && ms < 15000) clk.classList.add('low'); }
    const pts = el('span', { class: 'pts' }, s.match ? `${s.match.scores[i]} pt` : '');
    row.append(sw, nm, clk, pts);
    box.append(row);
  }
  if (s.match && !s.match.symmetric) box.append(el('p', { class: 'note' }, 'Custom position: not symmetric, so not guaranteed fair.'));
}

function tick() {
  if (!isLive() || $('room').hidden) return;
  for (const clk of document.querySelectorAll('.hb-seat .clk')) {
    const c = clk.dataset.colour;
    if (!c) continue;
    const ms = clockOf(c);
    clk.textContent = fmtClock(ms);
    clk.classList.toggle('low', ms !== null && ms < 15000);
  }
  // fade other people's pointers after a while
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
    if (!s.seats.every(Boolean) && !isLive()) box.append(el('p', { class: 'note' }, 'You are watching. Seats free up if a player leaves.'));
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
  const b = el('button', { class: ready ? '' : 'on' }, label);
  b.addEventListener('click', () => send({ type: 'ready', on: !ready }));
  box.append(b);
}

function renderSettings() {
  const s = S.state, box = $('hb-settings');
  const show = s.kind === 'game' && mySeat() >= 0 && mySeat() === s.host && !isLive();
  box.hidden = !show;
  if (!show) return;
  box.replaceChildren(el('span', { class: 'eyebrow' }, 'Room settings (host)'));
  const grid = el('div', { class: 'hb-opts' });
  const sel = (label, key, options) => {
    const l = el('label', {}, label);
    const x = el('select');
    for (const [v, t] of options) { const o = el('option', { value: v }, t); if (String(s.settings[key]) === v) o.selected = true; x.append(o); }
    x.addEventListener('change', () => send({ type: 'settings', settings: { [key]: key === 'clock' ? x.value : Number(x.value) } }));
    l.append(x);
    grid.append(l);
  };
  sel('Tree', 'size', [3, 4, 5, 6, 7, 8].map((n) => [String(n), `${n * 3} edges`]));
  sel('Clock', 'clock', [['1+2', '1 min + 2 s'], ['3+2', '3 min + 2 s'], ['5+5', '5 min + 5 s'], ['none', 'no clock']]);
  sel('Match', 'games', [['3', '3 games'], ['1', '1 game']]);
  box.append(grid, el('p', { class: 'note' }, 'Changing a setting starts a fresh match.'));
}

// ------------------------------------------------------------------ the value card
function renderValue(X) {
  const box = $('hb-value');
  box.replaceChildren();
  if (!X) return;
  const { st } = X;
  const n = H.counts(st);
  const live = H.remaining(st);
  box.append(miniPlane(n), el('span', { class: 'eyebrow' }, 'Value'));
  const big = el('div', { class: 'big' });
  const m = Math.min(...n);
  const r = n.map((x) => x - m);
  const terms = H.COLOURS.filter((c, i) => r[i]);
  if (!terms.length) big.append('0');
  terms.forEach((c, k) => { if (k) big.append(' + '); big.append(colourSpan(c, `${H.SIGN[c]}${r[H.COLOURS.indexOf(c)]}`)); });
  box.append(big, el('p', { class: 'note' }, `edges ⟨${n.join(', ')}⟩`));
  if (st.over) return;
  if (live.length === 3 && H.separated(st)) {
    const p = el('p');
    p.append('No colour holds up another, so this is the exact value. By counting, ', colourSpan(H.raceLoser(st)), ' goes out first.');
    box.append(p);
  } else if (live.length === 3) {
    box.append(el('p', {}, 'Colours are stacked, so there is no single value: the counts are only a guide, and someone may get to choose who goes out.'));
  } else {
    const p = el('p');
    p.append('Two left: ', colourSpan(live[0]), ' against ', colourSpan(live[1]), ', ordinary two-player Hackenbush. Its value is a number (engine).');
    box.append(p);
  }
}

function miniPlane(n) {
  const s = svg('svg', { viewBox: '-1.15 -1.15 2.3 2.3', class: 'mini', 'aria-hidden': 'true' });
  const dir = (c) => { const t = (H.ARM_DEG['RGB'.indexOf(c)] * Math.PI) / 180; return [Math.cos(t), -Math.sin(t)]; };
  for (const c of H.COLOURS) {
    // the losing zone of c: the 120 degree slice opposite its arm
    const t = (H.ARM_DEG['RGB'.indexOf(c)] + 180) * Math.PI / 180;
    const a1 = t - Math.PI / 3, a2 = t + Math.PI / 3;
    s.append(svg('path', { d: `M0 0 L${Math.cos(a1)} ${-Math.sin(a1)} A1 1 0 0 0 ${Math.cos(a2)} ${-Math.sin(a2)} Z`, fill: COL[c], 'fill-opacity': 0.08 }));
    const [x, y] = dir(c);
    s.append(svg('line', { x1: 0, y1: 0, x2: x, y2: y, stroke: COL[c], 'stroke-width': 0.035 }));
  }
  const m = Math.min(...n);
  const r = n.map((x) => x - m);
  let px = 0, py = 0;
  H.COLOURS.forEach((c, i) => { const [x, y] = dir(c); px += r[i] * x; py += r[i] * y; });
  // one lattice step is 0.28 of the radius; far-away values are pulled in to stay inside the circle
  const len = Math.hypot(px, py);
  const scale = len > 0 ? Math.min(0.28, 0.85 / len) : 0;
  s.append(svg('rect', { x: px * scale - 0.07, y: py * scale - 0.07, width: 0.14, height: 0.14, fill: INK, transform: `rotate(45 ${px * scale} ${py * scale})` }));
  return s;
}

// ------------------------------------------------------------------ engine
function engineAllowed() {
  // Fairness: the three players do not get the solver during their own live game.
  if (!S.engineOn) return false;
  if (isLive() && mySeat() >= 0) return false;
  return true;
}

function renderEngine(X) {
  const box = $('hb-engine');
  const allowed = engineAllowed() && X && !X.st.over;
  box.hidden = !allowed && !(isLive() && mySeat() >= 0);
  box.replaceChildren(el('span', { class: 'eyebrow' }, 'Engine'));
  if (isLive() && mySeat() >= 0) { box.append(el('p', { class: 'note' }, 'Off for players during a game. It comes back when the game ends.')); return; }
  if (!allowed) return;
  const key = `${X.v.code}|${X.v.actions.join(',')}`;
  if (S.eng.key !== key) {
    S.eng.key = key;
    S.eng.result = null;
    if (!S.eng.worker) {
      S.eng.worker = new Worker(new URL('./hb-engine.js', import.meta.url), { type: 'module' });
      S.eng.worker.onmessage = (ev) => {
        if (ev.data.id !== S.eng.seq) return;
        S.eng.result = ev.data.result || { error: ev.data.error };
        const Y = shownState();
        renderEngine(Y);
        drawMarks(Y);
      };
    }
    S.eng.seq++;
    S.eng.worker.postMessage({ id: S.eng.seq, code: X.v.code, actions: X.v.actions });
  }
  const R = S.eng.result;
  if (!R) { box.append(el('p', { class: 'note' }, 'Solving…')); return; }
  if (R.error) { box.append(el('p', { class: 'note' }, R.error)); return; }
  const dl = el('dl');
  const set = (list) => { const f = document.createDocumentFragment(); list.forEach((c, k) => { if (k) f.append(', '); f.append(colourSpan(c)); }); return f; };
  if (R.conway !== undefined) {
    const dd = el('dd');
    if (!R.conway) dd.append('too large to solve yet');
    else {
      const { left, right, value } = R.conway;
      dd.append(`${fraction(value)} `);
      if (value > 0) dd.append('(', colourSpan(left), ' wins whoever starts)');
      else if (value < 0) dd.append('(', colourSpan(right), ' wins whoever starts)');
      else dd.append('(the player to move loses: ', colourSpan(R.turn), ')');
    }
    dl.append(el('dt', {}, 'Conway value'), dd);
  } else {
    const a = el('dd');
    if (!R.nextOut) a.append('too large to solve yet');
    else { a.append(set(R.nextOut)); if (R.nextOut.length > 1) a.append(' — someone else decides'); }
    dl.append(el('dt', {}, 'Could go out next'), a);
    const safe = Object.entries(R.safe || {}).filter(([, v]) => v).map(([c]) => c);
    const unknown = Object.values(R.safe || {}).some((v) => v === null);
    const b = el('dd');
    if (unknown) b.append('too large to solve yet'); else if (safe.length) b.append(set(safe)); else b.append('nobody');
    dl.append(el('dt', {}, 'Safe from a coalition'), b);
  }
  box.append(dl, el('p', { class: 'note' }, 'Marks on the board: ● a safe cut for the player to move, ◐ depends on someone else, ○ goes out.'));
}

// ------------------------------------------------------------------ board drawing
function drawBoard(X) {
  const box = $('hb-board');
  if (!X) { box.replaceChildren(); return; }
  if (S.board.code !== X.v.code) buildBoard(X.pos, X.v.code);
  const { st } = X;
  // edges that fell on the last action, drawn as ghosts
  let fell = new Set();
  if (X.v.actions.length) {
    try {
      const prev = H.replay(X.pos, X.v.actions.slice(0, -1), true);
      prev.alive.forEach((a, i) => { if (a && !st.alive[i]) fell.add(i); });
    } catch { fell = new Set(); }
  }
  S.board.els.forEach((g, i) => {
    const alive = st.alive[i];
    const frozen = alive && st.out.includes(st.pos.col[i]);
    g.style.display = alive || fell.has(i) ? '' : 'none';
    g.classList.toggle('ghost', !alive);
    g.vis.setAttribute('stroke-dasharray', !alive ? '0.08 0.08' : frozen ? '0.02 0.06' : 'none');
    g.vis.setAttribute('stroke-opacity', !alive ? 0.25 : 1);
    g.hit.style.cursor = canInteract(st, i) ? 'pointer' : 'default';
  });
  S.board.st = st;
  previewHover();
  drawOverlay();
  drawMarks(X);
}

function buildBoard(pos, code) {
  const box = $('hb-board');
  box.replaceChildren();
  const tips = H.layout(pos).map(([x, y]) => [x, -y]);
  const xs = [0, ...tips.map((t) => t[0])], ys = [0, ...tips.map((t) => t[1])];
  const pad = 0.8;
  const minX = Math.min(...xs) - pad, maxX = Math.max(...xs) + pad, minY = Math.min(...ys) - pad, maxY = Math.max(...ys) + pad;
  box.setAttribute('viewBox', `${minX} ${minY} ${maxX - minX} ${maxY - minY}`);
  const edges = svg('g'), marks = svg('g'), overlay = svg('g');
  const els = pos.par.map((p, i) => {
    const [x1, y1] = p < 0 ? [0, 0] : tips[p];
    const [x2, y2] = tips[i];
    const g = svg('g');
    const vis = svg('line', { x1, y1, x2, y2, stroke: COL[pos.col[i]], 'stroke-width': 0.11, 'stroke-linecap': 'butt' });
    const hit = svg('line', { x1, y1, x2, y2, stroke: 'transparent', 'stroke-width': 0.5 });
    const node = svg('rect', { x: x2 - 0.06, y: y2 - 0.06, width: 0.12, height: 0.12, fill: INK });
    g.append(vis, node, hit);
    hit.addEventListener('pointerenter', () => setHover(i));
    hit.addEventListener('pointerleave', () => setHover(null));
    hit.addEventListener('click', () => clickEdge(i));
    g.vis = vis; g.hit = hit; g.node = node; g.mid = [(x1 + x2) / 2, (y1 + y2) / 2];
    edges.append(g);
    return g;
  });
  const hub = svg('rect', { x: -0.14, y: -0.14, width: 0.28, height: 0.28, fill: INK });
  box.append(edges, hub, marks, overlay);
  S.board = { code, tips, els, marks, overlay, sub: H.subtrees(pos), st: null };
}

function setHover(e) {
  S.hover = e;
  previewHover();
  const v = shown();
  if (v?.analysis && !isLive()) {
    const now = Date.now();
    if (now - S.lastHoverSent > 90 || e === null) { S.lastHoverSent = now; send({ type: 'hover', e }); }
  }
}

/** Show what would fall if the hovered edge were cut. */
function previewHover() {
  const st = S.board.st;
  S.board.els.forEach((g) => { g.vis.removeAttribute('opacity'); });
  if (S.hover === null || !st || !canInteract(st, S.hover)) return;
  for (const x of S.board.sub[S.hover]) if (st.alive[x]) S.board.els[x].vis.setAttribute('opacity', 0.35);
}

function drawOverlay() {
  const layer = S.board.overlay;
  if (!layer) return;
  layer.replaceChildren();
  for (const [, o] of S.others) {
    const g = S.board.els[o.e];
    if (!g || g.style.display === 'none') continue;
    const [x, y] = g.mid;
    layer.append(svg('circle', { cx: x, cy: y, r: 0.2, fill: 'none', stroke: GOLD, 'stroke-width': 0.04 }));
    const t = svg('text', { x: x + 0.26, y: y - 0.18, 'font-size': 0.24, fill: SOFT, 'font-family': 'Pagella, Palatino, serif' });
    t.textContent = o.name;
    layer.append(t);
  }
}

function drawMarks(X) {
  const layer = S.board.marks;
  if (!layer) return;
  layer.replaceChildren();
  const R = S.eng.result;
  if (!X || !R || !R.cuts || !engineAllowed() || S.eng.key !== `${X.v.code}|${X.v.actions.join(',')}`) return;
  const mover = R.turn;
  for (const c of R.cuts) {
    let kind = null;
    if (R.conway !== undefined) {
      if (c.value === null) continue;
      const left = R.conway?.left ?? R.live[0];
      kind = (mover === left ? c.value >= 0 : c.value <= 0) ? 'good' : 'bad';
    } else {
      if (!c.nextOut) continue;
      kind = !c.nextOut.includes(mover) ? 'good' : c.nextOut.length === 1 ? 'bad' : 'maybe';
    }
    const [x, y] = S.board.els[c.e].mid;
    const r = 0.11;
    if (kind === 'good') layer.append(svg('circle', { cx: x, cy: y, r, fill: INK }));
    else if (kind === 'bad') layer.append(svg('circle', { cx: x, cy: y, r, fill: '#fff', stroke: INK, 'stroke-width': 0.03 }));
    else {
      layer.append(svg('circle', { cx: x, cy: y, r, fill: '#fff', stroke: INK, 'stroke-width': 0.03 }));
      layer.append(svg('path', { d: `M${x} ${y - r} A${r} ${r} 0 0 1 ${x} ${y + r} Z`, fill: INK }));
    }
  }
  for (const m of layer.children) m.style.pointerEvents = 'none';
}

function clickEdge(e) {
  const X = shownState();
  if (!X || !canInteract(X.st, e)) return;
  if (X.v.analysis) send({ type: 'an', op: 'act', a: e, ply: X.v.cursor });
  else send({ type: 'cut', e, ply: X.v.actions.length });
}

// ------------------------------------------------------------------ moves, chat, people
const edgeName = (pos, e) => {
  const c = pos.col[e];
  let k = 0;
  for (let i = 0; i <= e; i++) if (pos.col[i] === c) k++;
  return `${c.toLowerCase()}${k}`;
};

function renderMoves(X) {
  const list = $('hb-moves');
  list.replaceChildren();
  if (!X) return;
  const { v, pos } = X;
  // the finished game is loaded on the analysis board too, so its forfeit reasons apply there as well
  const forfeits = v.code === S.state.match?.code ? S.state.game?.forfeits || {} : {};
  let st;
  try { st = H.start(pos); } catch { return; }
  v.all.forEach((a, i) => {
    const li = el('li');
    const before = [...st.out];
    const mover = st.turn;
    if (typeof a === 'number') {
      const fell = H.apply(st, a, true);
      if (fell === null) return;
      li.append(colourSpan(mover), ` cuts ${edgeName(pos, a)}${fell.length > 1 ? ` (${fell.length} fall)` : ''}`);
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
  const here = list.querySelector('.here') || list.lastElementChild;
  if (here) here.scrollIntoView({ block: 'nearest' });
}

function renderPeople() {
  const p = S.state.people || [];
  $('hb-people').textContent = `· ${p.length} here`;
  $('hb-people').title = p.map((x) => x.name).join(', ');
  $('hb-chatin').disabled = isLive() && mySeat() < 0 && S.state.kind === 'game';
  $('hb-chatin').placeholder = $('hb-chatin').disabled ? 'only the players chat during a game' : 'say something';
}

function chatLine(m) {
  const li = el('li');
  const who = el('b', {}, `${m.name}: `);
  if (m.colour) who.style.color = COL[m.colour];
  li.append(who, m.text);
  appendChat(li);
}

function sysLine(text) { appendChat(el('li', { class: 'sys' }, text)); }

function appendChat(li) {
  const log = $('hb-chatlog');
  log.append(li);
  while (log.children.length > 120) log.firstChild.remove();
  log.scrollTop = log.scrollHeight;
}

// ------------------------------------------------------------------ analysis tools
function analysisTool(op) {
  const A = S.state?.analysis;
  if (!A || isLive()) return;
  if (op === 'first') send({ type: 'an', op: 'goto', ply: 0 });
  if (op === 'prev') send({ type: 'an', op: 'goto', ply: A.cursor - 1 });
  if (op === 'next') send({ type: 'an', op: 'goto', ply: A.cursor + 1 });
  if (op === 'last') send({ type: 'an', op: 'goto', ply: A.actions.length });
  if (op === 'pass') send({ type: 'an', op: 'act', a: 'p', ply: A.cursor });
  if (op === 'new') send({ type: 'an', op: 'new', size: S.state.settings?.size });
  if (op === 'engine') { S.engineOn = !S.engineOn; render(); }
  if (op === 'copy') copy(`${A.code}${A.actions.length ? `|${A.actions.join(',')}` : ''}`, document.querySelector('[data-an="copy"]'));
  if (op === 'load') showLoad();
}

function showLoad() {
  const bar = $('hb-antools');
  if (bar.querySelector('input')) return;
  const input = el('input', { type: 'text', placeholder: 'position code, optionally |moves', spellcheck: 'false' });
  const ok = el('button', {}, 'ok');
  const done = () => { input.remove(); ok.remove(); };
  const go = () => {
    const [code, moves] = input.value.trim().split('|');
    if (!H.decode(code)) { sysLine('That is not a position code.'); return; }
    const actions = (moves || '').split(',').filter(Boolean).map((a) => (/^\d+$/.test(a) ? Number(a) : a));
    send({ type: 'an', op: 'load', code, actions, cursor: actions.length });
    done();
  };
  input.addEventListener('keydown', (e) => { if (e.key === 'Enter') go(); if (e.key === 'Escape') done(); });
  ok.addEventListener('click', go);
  bar.append(input, ok);
  input.focus();
}

function onKey(e) {
  if (!S.room || e.target.closest('input, select, textarea')) return;
  const A = S.state?.analysis;
  if (!A || isLive() || S.tab !== 'analysis') return;
  if (e.key === 'ArrowLeft') analysisTool('prev');
  else if (e.key === 'ArrowRight') analysisTool('next');
  else if (e.key === 'Home') analysisTool('first');
  else if (e.key === 'End') analysisTool('last');
  else if (e.key === 'e') analysisTool('engine');
  else return;
  e.preventDefault();
}

async function copy(text, button) {
  try { await navigator.clipboard.writeText(text); } catch { sysLine(text); return; }
  if (button) { const t = button.textContent; button.textContent = 'copied'; setTimeout(() => { button.textContent = t; }, 1200); }
}
