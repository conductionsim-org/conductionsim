// Valdés curves: the 3D trajectory (A(t), B(t), t) of the median beat for the 16 orthogonal lead pairs
// of the idealized 12-lead geometry (after Bermejo Valdés, J Electrocardiol 2026;95:154191).
// The EKG is the one open in the simulator (handed over through sessionStorage); everything stays in the browser.
(function () {
  'use strict';
    const $ = s => document.querySelector(s);
  const D2R = Math.PI / 180;
  const LEADS = ['I', 'II', 'III', 'aVR', 'aVL', 'aVF', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];
  const fr = a => [Math.cos(a * D2R), Math.sin(a * D2R), 0], pr = a => [Math.cos(a * D2R), 0, Math.sin(a * D2R)];
  // idealized lead directions: x left, y inferior, z anterior
  const U = { I: fr(0), II: fr(60), III: fr(120), aVR: fr(-150), aVL: fr(-30), aVF: fr(90), V1: pr(120), V2: pr(90), V3: pr(75), V4: pr(60), V5: pr(30), V6: pr(0) };
  const PAIRS = [['I', 'aVF', 'F'], ['II', 'aVL', 'F'], ['III', 'aVR', 'F'], ['V1', 'V5', 'H'],
    ['V2', 'V6', 'H'], ['aVF', 'V1', 'aVF×V'], ['aVF', 'V2', 'aVF×V'], ['aVF', 'V3', 'aVF×V'],
    ['aVF', 'V4', 'aVF×V'], ['aVF', 'V5', 'aVF×V'], ['aVF', 'V6', 'aVF×V'], ['V2', 'I', 'V2×limb'],
    ['V2', 'II', 'V2×limb'], ['V2', 'III', 'V2×limb'], ['V2', 'aVR', 'V2×limb'], ['V2', 'aVL', 'V2×limb']];
  const TRACE = '#ddd78d', JRED = '#c08478';

  const S = { beat: null, th: 0, ps: -34, ph: 20, zoom: 1, win: 'qrs', walls: true };


  // ------------------------------------------------------------------ the EKG handed over by the simulator
  // limb leads missing from the source are derived from any two of I, II, III
  function fillDerived(L) {
    const der = new Set(), n = (L.I || L.II || L.III || L.V1 || []).length;
    const mk = f => { const o = new Float64Array(n); for (let i = 0; i < n; i++) o[i] = f(i); return o; };
    if (!L.I && L.II && L.III) { L.I = mk(i => L.II[i] - L.III[i]); der.add('I'); }
    if (!L.II && L.I && L.III) { L.II = mk(i => L.I[i] + L.III[i]); der.add('II'); }
    if (L.I && L.II) {
      const I = L.I, II = L.II;
      if (!L.III) { L.III = mk(i => II[i] - I[i]); der.add('III'); }
      if (!L.aVR) { L.aVR = mk(i => -(I[i] + II[i]) / 2); der.add('aVR'); }
      if (!L.aVL) { L.aVL = mk(i => I[i] - II[i] / 2); der.add('aVL'); }
      if (!L.aVF) { L.aVF = mk(i => II[i] - I[i] / 2); der.add('aVF'); }
    }
    return der;
  }
  function readShared() {
    let o = null; try { o = JSON.parse(sessionStorage.getItem('conductionsim-ekg') || 'null'); } catch (e) { o = null; }
    if (!o || typeof o !== 'object' || !o.L || !(o.fs > 0)) return null;
    const L = {}; let n = 0;
    for (const k of LEADS) { const a = o.L[k]; if (Array.isArray(a) && a.length > 10) { L[k] = Float64Array.from(a, v => +v || 0); n = Math.max(n, a.length); } }
    if (!n) return null;
    const der = fillDerived(L);
    const on = Math.max(0, Math.min(n - 2, Math.round(+o.on || 0))), off = Math.max(on + 1, Math.min(n - 1, Math.round(+o.off || on + 1)));
    return { fs: +o.fs, n, on, off, L, der, hr: +o.hr || 0, qrs: +o.qrs || 0, pr: o.pr > 0 ? +o.pr : null, qtc: o.qtc > 0 ? +o.qtc : null, nBeats: +o.nBeats || 1, label: String(o.label || 'EKG'), kind: o.kind === 'model' ? 'model' : 'measured' };
  }

  // ------------------------------------------------------------------ view state
  let M;
  function mat() {
    const c = Math.cos(S.th * D2R), s = Math.sin(S.th * D2R), cy = Math.cos(S.ps * D2R), sy = Math.sin(S.ps * D2R), cx = Math.cos(S.ph * D2R), sx = Math.sin(S.ph * D2R);
    const Rt = [[1, 0, 0], [0, c, s], [0, -s, c]], Ry = [[cy, 0, sy], [0, 1, 0], [-sy, 0, cy]], Rx = [[1, 0, 0], [0, cx, -sx], [0, sx, cx]];
    const mul = (A, B) => A.map(r => [0, 1, 2].map(j => r[0] * B[0][j] + r[1] * B[1][j] + r[2] * B[2][j])); M = mul(Rx, mul(Ry, Rt));
  }
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

  const grid = $('#grid'), cells = [];
  grid.innerHTML = PAIRS.map(p => `<div class="cell"><div class="hd"><span class="pair"><span class="a">${p[0]}</span><span class="p">⟂</span><span class="b">${p[1]}</span><small data-der></small></span><span class="tag">${p[2]}</span></div><canvas class="cv" tabindex="0" aria-label="3D curve of ${p[0]} and ${p[1]} against time"></canvas><div class="ro"></div></div>`).join('');
  grid.querySelectorAll('.cell').forEach((el, i) => { const cv = el.querySelector('canvas'); cells.push({ p: PAIRS[i], cv, ctx: cv.getContext('2d'), ro: el.querySelector('.ro'), der: el.querySelector('[data-der]'), W: 0, H: 0 }); });
  const cellObs = new ResizeObserver(es => { for (const e of es) { const c = cells.find(c => c.cv === e.target); if (!c) continue; const r = e.contentRect, d = Math.min(devicePixelRatio || 1, 2);
    c.W = r.width; c.H = r.height; c.cv.width = Math.round(r.width * d); c.cv.height = Math.round(r.height * d); c.ctx.setTransform(d, 0, 0, d, 0, 0); } req(); });
  cells.forEach(c => cellObs.observe(c.cv));

  const TX = 1.5, LX = 1.6;
  function windowIdx(b) {
    if (S.win === 'qrs') return [Math.max(0, b.on - Math.round(0.03 * b.fs)), Math.min(b.n - 1, b.off + Math.round(0.08 * b.fs))];
    return [0, b.n - 1];
  }
  function isJ(b, j) { const w = 0.02 * b.fs; return j >= b.off - w && j <= b.off + w; }

  function draw(c) {
    const { ctx, W, H } = c; if (!W) return;
    ctx.fillStyle = '#171513'; ctx.fillRect(0, 0, W, H);
    const b = S.beat;
    if (!b) { ctx.fillStyle = '#7c7569'; ctx.font = '13px system-ui,sans-serif'; ctx.textAlign = 'center'; ctx.fillText('Load an EKG', W / 2, H / 2); return; }
    const A = b.L[c.p[0]], B = b.L[c.p[1]];
    if (!A || !B) { ctx.fillStyle = '#aca392'; ctx.font = '13px system-ui,sans-serif'; ctx.textAlign = 'center'; ctx.fillText((!A ? c.p[0] : c.p[1]) + ' not in this recording', W / 2, H / 2); return; }
    const [j0, j1] = windowIdx(b), k = LX / b.amax;
    const S0 = S.zoom * Math.min(W * 1.25, H) / 4.6, cx = W / 2, cy = H / 2;
    const tm = j => ((j - j0) / (j1 - j0) * 2 - 1) * TX;
    const P = (x, y, z) => [cx + S0 * (M[0][0] * x + M[0][1] * y + M[0][2] * z), cy - S0 * (M[1][0] * x + M[1][1] * y + M[1][2] * z)];
    const EXT = [TX, LX, LX], side = [0, 1, 2].map(q => M[2][q] > 0 ? -1 : 1);
    // grid ticks: time from QRS onset, amplitude in mV
    const tStep = S.win === 'full' ? 100 : 20, tT = [];
    const msOf = j => (j - b.on) / b.fs * 1000;
    for (let t = Math.ceil(msOf(j0) / tStep) * tStep; t <= msOf(j1); t += tStep) tT.push(tm(b.on + t / 1000 * b.fs));
    const aStep = b.amax > 3 ? 1 : 0.5, tL = []; for (let v = -Math.floor(b.amax / aStep) * aStep; v <= b.amax + 1e-9; v += aStep) tL.push(v * k);
    const tk = [tT, tL, tL];
    const pt = (q, i, jj, vq, vi, vj) => { const v = [0, 0, 0]; v[q] = vq; v[i] = vi; v[jj] = vj; return P(v[0], v[1], v[2]); };
    const line = (a, z) => { ctx.moveTo(a[0], a[1]); ctx.lineTo(z[0], z[1]); };
    ctx.lineWidth = 1;
    for (let q = 0; q < 3; q++) { const i = (q + 1) % 3, jj = (q + 2) % 3, f = side[q] * EXT[q];
      ctx.beginPath(); ctx.strokeStyle = '#2b2924';
      for (const v of tk[i]) line(pt(q, i, jj, f, v, -EXT[jj]), pt(q, i, jj, f, v, EXT[jj]));
      for (const v of tk[jj]) line(pt(q, i, jj, f, -EXT[i], v), pt(q, i, jj, f, EXT[i], v)); ctx.stroke();
      ctx.beginPath(); ctx.strokeStyle = '#423e38';
      const cr = [[-1, -1], [1, -1], [1, 1], [-1, 1], [-1, -1]].map(z => pt(q, i, jj, f, z[0] * EXT[i], z[1] * EXT[jj]));
      ctx.moveTo(cr[0][0], cr[0][1]); for (const z of cr) ctx.lineTo(z[0], z[1]); ctx.stroke(); }
    if (S.walls) { ctx.lineWidth = 1.2;
      for (let q = 0; q < 3; q++) { const f = side[q] * EXT[q];
        for (const red of [false, true]) { ctx.beginPath(); ctx.strokeStyle = red ? 'rgba(192,132,120,.45)' : 'rgba(221,215,141,.24)'; let on = false;
          for (let j = j0; j <= j1; j++) { if (isJ(b, j) !== red) { on = false; continue; } const v = [tm(j), A[j] * k, B[j] * k]; v[q] = f; const z = P(v[0], v[1], v[2]); if (on) ctx.lineTo(z[0], z[1]); else { ctx.moveTo(z[0], z[1]); on = true; } }
          ctx.stroke(); } } }
    ctx.lineWidth = 1; ctx.strokeStyle = '#787165'; ctx.beginPath(); line(P(-TX, 0, 0), P(TX + .08, 0, 0)); ctx.stroke();
    ctx.strokeStyle = '#93a29b'; ctx.beginPath(); line(P(-TX, 0, 0), P(-TX, LX, 0)); ctx.stroke();
    ctx.strokeStyle = '#dcbf85'; ctx.beginPath(); line(P(-TX, 0, 0), P(-TX, 0, LX)); ctx.stroke();
    ctx.font = '600 12px system-ui,sans-serif'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    const lab = (s, z, col) => { ctx.fillStyle = col; ctx.fillText(s, z[0], z[1]); };
    lab('t', P(TX + .2, 0, 0), '#aca392'); lab(c.p[0], P(-TX, LX + .25, 0), '#93a29b'); lab(c.p[1], P(-TX, 0, LX + .25), '#dcbf85');
    // subtle polarity marks at both ends of each lead axis, set just beside the axis line
    ctx.font = '500 11px system-ui,sans-serif';
    const sign = (pos, neg, col) => { const d = [pos[0] - neg[0], pos[1] - neg[1]], l = Math.hypot(d[0], d[1]) || 1, n = [-d[1] / l * 8, d[0] / l * 8];
      lab('+', [pos[0] + n[0], pos[1] + n[1]], col); lab('\u2212', [neg[0] + n[0], neg[1] + n[1]], col); };
    sign(P(-TX, LX, 0), P(-TX, -LX, 0), 'rgba(147,162,155,.55)'); sign(P(-TX, 0, LX), P(-TX, 0, -LX), 'rgba(220,191,133,.55)');
    ctx.lineWidth = 2; ctx.lineJoin = 'round'; ctx.lineCap = 'round';
    let cur = null, last = null; ctx.beginPath();
    for (let j = j0; j <= j1; j++) { const red = isJ(b, j), z = P(tm(j), A[j] * k, B[j] * k);
      if (red !== cur) { if (cur !== null) ctx.stroke(); ctx.beginPath(); ctx.strokeStyle = red ? JRED : TRACE; cur = red; ctx.moveTo((last || z)[0], (last || z)[1]); }
      ctx.lineTo(z[0], z[1]); last = z; }
    ctx.stroke();
    let txt;
    if (Math.abs(S.ps) < 4 && Math.abs(S.ph) < 4) {
      const ua = U[c.p[0]], ub = U[c.p[1]], cs = Math.cos(S.th * D2R), sn = Math.sin(S.th * D2R), d = [0, 1, 2].map(i => cs * ua[i] + sn * ub[i]);
      let best = null, bd = 0; for (const n of LEADS) { const u = U[n], dt = u[0] * d[0] + u[1] * d[1] + u[2] * d[2]; if (Math.abs(dt) > Math.abs(bd)) { bd = dt; best = n; } }
      txt = Math.abs(bd) > Math.cos(5 * D2R) ? `Vertical axis ≈ <b>${bd < 0 ? '−' : ''}${best}</b>` : `Vertical axis = ${c.p[0]}·cos θ + ${c.p[1]}·sin θ`;
    } else txt = 'Oblique view';
    if (c.ro._t !== txt) { c.ro.innerHTML = txt; c.ro._t = txt; }
  }

  let pend = false;
  function req() { if (!pend) { pend = true; requestAnimationFrame(() => { pend = false; mat(); for (const c of cells) draw(c); }); } }

  // ------------------------------------------------------------------ median beats and source panels
  const med = $('#med'), mx = med.getContext('2d');
  function drawMedian() {
    const r = med.getBoundingClientRect(), d = Math.min(devicePixelRatio || 1, 2); if (!r.width) return;
    med.width = Math.round(r.width * d); med.height = Math.round(r.height * d); mx.setTransform(d, 0, 0, d, 0, 0);
    const W = r.width, H = r.height, b = S.beat; mx.fillStyle = '#171513'; mx.fillRect(0, 0, W, H);
    if (!b) return;
    const rows = [['I', 'II', 'III', 'aVR', 'aVL', 'aVF'], ['V1', 'V2', 'V3', 'V4', 'V5', 'V6']], cw = W / 6, rh = H / 2, sy = rh * 0.42 / b.amax;
    rows.forEach((row, ri) => row.forEach((nm, ci) => {
      const x0 = ci * cw, y0 = ri * rh, mid = y0 + rh * 0.55, s = b.L[nm], sx = (cw - 8) / (b.n - 1);
      mx.strokeStyle = '#2b2924'; mx.lineWidth = 1; mx.beginPath();
      for (let t = Math.ceil(-b.on / b.fs * 10) / 10; t <= (b.n - b.on) / b.fs; t += 0.1) { const x = x0 + 4 + (b.on + t * b.fs) * sx; mx.moveTo(x, y0 + 4); mx.lineTo(x, y0 + rh - 4); }
      mx.moveTo(x0 + 4, mid); mx.lineTo(x0 + cw - 4, mid); mx.stroke();
      mx.strokeStyle = '#312e29'; mx.strokeRect(x0 + .5, y0 + .5, cw - 1, rh - 1);
      mx.fillStyle = '#f8ead3'; mx.font = '600 12px system-ui,sans-serif'; mx.textAlign = 'left'; mx.textBaseline = 'top';
      mx.fillText(nm + (b.der.has(nm) ? ' (derived)' : ''), x0 + 7, y0 + 5);
      if (!s) { mx.fillStyle = '#7c7569'; mx.fillText('not recorded', x0 + 7, y0 + 22); return; }
      mx.lineWidth = 1.5; let cur = null;
      for (let j = 0; j < b.n; j++) { const red = isJ(b, j), x = x0 + 4 + j * sx, y = mid - s[j] * sy;
        if (red !== cur) { if (cur !== null) { mx.lineTo(x, y); mx.stroke(); } mx.beginPath(); mx.strokeStyle = red ? JRED : TRACE; mx.moveTo(x, y); cur = red; } else mx.lineTo(x, y); }
      mx.stroke();
    }));
  }
  function setBeat(b) {
    S.beat = b; const st = $('#status');
    if (!b) {
      st.innerHTML = 'No EKG from the simulator yet. <a href="./">Open the simulator</a>, choose a sample or upload an EKG, then come back here.';
      req(); drawMedian(); return;
    }
    let amax = 0.5; for (const nm in b.L) for (const v of b.L[nm]) amax = Math.max(amax, Math.abs(v));
    b.amax = Math.ceil(amax * 4) / 4;
    for (const c of cells) { const ds = c.p.filter(p => b.der.has(p)); c.der.textContent = ds.length ? ' · ' + ds.join(', ') + ' derived' : ''; }
    const ms = v => v != null && isFinite(v) ? Math.round(v) + ' ms' : '—';
    st.innerHTML = `PRI ${ms(b.pr)} · QRSd ${ms(b.qrs)} · QTc ${ms(b.qtc)} · <i>Scaled ±${b.amax.toFixed(2)} mV</i>`;
    req(); drawMedian();
  }
  const medObs = new ResizeObserver(() => drawMedian()); medObs.observe(med);

  // ------------------------------------------------------------------ controls
  const thI = $('#th'), thV = $('#thv'), wrapA = a => ((a + 540) % 360) - 180;
  function syncTh() { thI.value = Math.round(S.th); thV.textContent = Math.round(S.th) + '°'; }
  thI.addEventListener('input', () => { S.th = +thI.value; syncTh(); req(); });
  const view = (th, ps, ph) => { S.th = th; S.ps = ps; S.ph = ph; syncTh(); req(); };
  $('#vA').onclick = () => view(0, 0, 0); $('#vB').onclick = () => view(90, 0, 0); $('#vL').onclick = () => view(0, -90, 0); $('#vO').onclick = () => view(0, -34, 20);
  $('#zi').onclick = () => { S.zoom = Math.min(4, S.zoom * 1.2); req(); }; $('#zo').onclick = () => { S.zoom = Math.max(.4, S.zoom / 1.2); req(); };
  $('#win').onchange = e => { S.win = e.target.value; req(); };
  let drag = null;
  for (const c of cells) {
    c.cv.addEventListener('pointerdown', e => { drag = { x: e.clientX, y: e.clientY }; c.cv.setPointerCapture(e.pointerId); });
    c.cv.addEventListener('pointermove', e => { if (!drag) return; const dx = e.clientX - drag.x, dy = e.clientY - drag.y; drag = { x: e.clientX, y: e.clientY };
      if (e.shiftKey) { S.th = wrapA(S.th + dx * .6); syncTh(); } else { S.ps = wrapA(S.ps + dx * .5); S.ph = Math.max(-89, Math.min(89, S.ph + dy * .5)); } req(); });
    const up = () => { drag = null; }; c.cv.addEventListener('pointerup', up); c.cv.addEventListener('pointercancel', up);
    c.cv.addEventListener('wheel', e => { if (!e.ctrlKey) return; e.preventDefault(); S.zoom = Math.max(.4, Math.min(4, S.zoom * Math.exp(-e.deltaY * .004))); req(); }, { passive: false });
    c.cv.addEventListener('keydown', e => { const k = e.key, s = e.shiftKey ? 10 : 3; let h = true;
      if (k === 'ArrowLeft') S.ps = wrapA(S.ps - s); else if (k === 'ArrowRight') S.ps = wrapA(S.ps + s); else if (k === 'ArrowUp') S.ph = Math.max(-89, S.ph - s); else if (k === 'ArrowDown') S.ph = Math.min(89, S.ph + s);
      else if (k === ',') { S.th = wrapA(S.th - s); syncTh(); } else if (k === '.') { S.th = wrapA(S.th + s); syncTh(); } else h = false; if (h) { e.preventDefault(); req(); } });
  }
  syncTh(); setBeat(readShared());
  // back/forward cache: re-read when the page is shown again after changing the EKG in the simulator
  addEventListener('pageshow', e => { if (e.persisted) setBeat(readShared()); });
})();
