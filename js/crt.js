// CS lead page: quadripolar coronary-sinus lead on the simulator's heart, paced 12-lead, fused activation map and a
// pacing-site heatmap. The baseline (intrinsic) beat is the model fitted to the EKG open on the other pages
// ('conductionsim-model', written by the simulator), or this page's own reading of the shared EKG.
(function () {
  'use strict';
  const $ = s => document.querySelector(s);
  const HE = window.HeartEngine, CM = window.CRTModel, DG = window.ECGDigitizer, IP = window.ECGInterpret, SH = window.EKGShare;
  const LEADS = ['I', 'II', 'III', 'aVR', 'aVL', 'aVF', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const S = { H: null, M: null, base: null, intr: null, rvq: 0, Trv: null, picks: [], pick: 0, cur: null, view: 'ecg', mapmode: 'act', metric: 'comp',
    heat: null, heatKey: '', seg: null, playT: null, srcT: 0, img: null, sampleName: null, gen: 0,
    cfg: { model: '1458Q', branch: 'lat', depth: 50, vec: 'M2-P4', vec2: 'P4-M2', mpp: false, d12: 5, mode: 'biv', vv: 0, sync: 50 } };
  const yieldUI = () => new Promise(r => setTimeout(r, 0));
  function setStatus(t, err) { const s = $('#status'); s.innerHTML = t; s.classList.toggle('err', !!err); }
  function progress(f) { const p = $('#prog'); if (f == null || f >= 1) { p.classList.remove('on'); return; } p.classList.add('on'); p.firstElementChild.style.width = Math.round(f * 100) + '%'; }

  // ------------------------------------------------------------------ model
  async function loadAssets() {
    const [hr, br] = await Promise.all([fetch('assets/heart.json'), fetch('assets/heart.bin')]);
    if (!hr.ok || !br.ok) throw new Error('model files could not be loaded');
    const hdr = await hr.json(), bin = new Uint8Array(await br.arrayBuffer());
    let buf; if (bin[0] === 0x1f && bin[1] === 0x8b) buf = await new Response(new Blob([bin]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer(); else buf = bin.buffer;
    const T = { u1: Uint8Array, u2: Uint16Array, i2: Int16Array }, A = Object.assign({}, hdr);
    for (const [k, [off, t, n]] of Object.entries(hdr.fields)) A[k] = new T[t](buf, off, n);
    return A;
  }
  function calibrate() { // as the simulator: P onset -> QRS onset with no nodal delay, model QT, lead II R = 1 mV
    const H = S.H, r0 = HE.simulate(H, { avnDelay: 0 }); S.prBase = r0.vmin; S.qtBase = (r0.rmax + 25) - r0.vmin;
    let mx = 0; const L = r0.ecg.leads.II; for (let b = Math.floor(r0.vmin); b < r0.vmax + 10; b++) mx = Math.max(mx, Math.abs(L[b])); H.gain = 1.0 / (mx || 1);
  }
  const NOAV = ['af', 'afl', 'vt', 'chb', 'junctional'];
  function engineFrom(sc) { // the simulator's scenario -> engine parameters (conducted beat)
    const e = { rhythm: 'sinus', blocks: Object.assign({}, sc.blocks || {}), myoCV: sc.myoCV };
    e.avnDelay = Math.max(15, (sc.pr || 160) - S.prBase);
    const rr = 60000 / (sc.hr || 70), qt = sc.qt || 400 * Math.sqrt(rr / 1000); e.repol = { apdV: Math.max(150, 270 + (qt - S.qtBase)) };
    if (sc.retro != null) e.retro = sc.retro; if (sc.er) e.er = sc.er; return e;
  }
  function demoBase() { return { e: { rhythm: 'sinus', blocks: { LBB: true }, avnDelay: 180 - S.prBase, myoCV: 0.45 }, atria: true, av: true, orient: null, hr: 70, label: 'Model: left bundle branch block' }; }
  function readModel() { try { const o = JSON.parse(sessionStorage.getItem('conductionsim-model') || 'null'); return o && o.e ? o : null; } catch (e) { return null; } }

  // ------------------------------------------------------------------ fit to a measured EKG (as the simulator: conduction velocity, then orientation)
  function corr(a, b) { const n = Math.min(a.length, b.length); let ma = 0, mb = 0; for (let i = 0; i < n; i++) { ma += a[i]; mb += b[i]; } ma /= n; mb /= n; let sab = 0, saa = 0, sbb = 0; for (let i = 0; i < n; i++) { const x = a[i] - ma, y = b[i] - mb; sab += x * y; saa += x * x; sbb += y * y; } return sab / Math.sqrt(saa * sbb || 1); }
  const LAGS = [-24, -16, -8, 0, 8, 16, 24];
  function fitWindow(m) { const W = Math.round(Math.max(90, Math.min(200, m.qrs || 110))) + 20, out = {};
    for (const l of LEADS) { const md = m.med[l]; if (!md) continue; const s = md.sig, a = new Float64Array(W + 10);
      for (let k = -10; k < W; k++) { const x = m.on + k * m.fs / 1000, i = Math.floor(x), f = x - i; a[k + 10] = (s[i] ?? 0) * (1 - f) + (s[i + 1] ?? s[i] ?? 0) * f; } out[l] = a; } return out; }
  function fitScore(leads, vmin, W) { let best = -9; for (const lag of LAGS) { let s = 0, n = 0; for (const l in W) { const a = W[l], L = leads[l], b = new Float64Array(a.length), o = Math.round(vmin) - 10 + lag; for (let k = 0; k < a.length; k++) b[k] = L[o + k] ?? 0; s += corr(a, b); n++; } if (n && s / n > best) best = s / n; } return best; }
  async function fit(sc, m) {
    const H = S.H, W = fitWindow(m); HE.setOrientation(H, null); let best = null;
    for (const cv of [...new Set([sc.myoCV || 0.6, 0.6, 0.5, 0.42])]) { const e = engineFrom(Object.assign({}, sc, { myoCV: cv === 0.6 ? undefined : cv })), sim = HE.simulate(H, e), s = fitScore(sim.ecg.leads, sim.vmin, W); if (!best || s > best.s) best = { e, sim, s }; await yieldUI(); }
    let bo = { x: 0, y: 0, z: 0 }, bv = best.s, k = 0; const pen = o => 0.0008 * (Math.abs(o.x) + Math.abs(o.y) + Math.abs(o.z));
    const tryO = async o => { if ([o.x, o.y, o.z].some(v => Math.abs(v) > 30)) return; HE.setOrientation(H, o); const ecg = HE.reforward(H, best.sim, best.e), v = fitScore(ecg.leads, best.sim.vmin, W) - pen(o); if (v > bv) { bv = v; bo = o; } if (++k % 6 === 0) { progress(0.3 + k / 72 * 0.6); await yieldUI(); } };
    for (const z of [-30, -15, 0, 15, 30]) for (const x of [-30, 0, 30]) for (const y of [-30, 0, 30]) await tryO({ x, y, z });
    const c = Object.assign({}, bo); for (const dz of [-8, 0, 8]) for (const dx of [-15, 0, 15]) for (const dy of [-15, 0, 15]) await tryO({ x: c.x + dx, y: c.y + dy, z: c.z + dz });
    return { e: best.e, orient: bo };
  }

  // ------------------------------------------------------------------ baseline and suggestions
  async function setBase(b) {
    const gen = ++S.gen;
    S.base = b; HE.setOrientation(S.H, b.orient || null);
    S.intr = S.M.run(b, { mode: 'intrinsic', model: '1458Q', branch: 'lat', depth: 50 });
    const rv = S.M.rvOnly(b); S.rvq = rv.qrs; S.Trv = rv.at; S.heat = null; S.seg = null;
    setStatus(esc(b.label)); progress(0.05);
    const picks = await CM.suggest(S.M, b, sav(), f => progress(0.05 + 0.9 * f)); if (gen !== S.gen) return;
    S.picks = picks.map((p, i) => Object.assign(p, { key: 'ABC'[i] }));
    S.seg = segMetrics(); progress(1);
    applyPick(0);
  }
  function sav() { const b = S.base; return b && b.atria && b.av && S.cfg.sync > 0 ? Math.max(40, S.intr.st.vmin - S.cfg.sync) : null; } // SyncAV: intrinsic AV minus offset
  function pickLabel(p) { const c = p.cfg; return { t: CM.BRANCHES[c.branch].name.replace(' (marginal)', '') + (c.mpp ? ' · MultiPoint' : ''), v: c.vec.replace('-', ' → ') + (c.mpp ? ' + ' + c.vec2.replace('-', ' → ') : '') }; }
  function drawPicks() {
    $('#picks').innerHTML = S.picks.map((p, i) => { const l = pickLabel(p); return `<button class="pick${S.pick === i ? ' on' : ''}" data-i="${i}"><span class="k">${p.key}</span><span class="t">${esc(l.t)}</span><span class="q">${Math.round(p.q.qrs)}</span><span class="v">${esc(l.v)}</span></button>`; }).join('');
    $('#picks').querySelectorAll('.pick').forEach(b => b.onclick = () => applyPick(+b.dataset.i));
  }
  function applyPick(i) { const p = S.picks[i]; if (!p) return; S.pick = i; Object.assign(S.cfg, { mpp: false, mode: 'biv', vv: 0 }, p.cfg); syncControls(); update(); }

  // ------------------------------------------------------------------ simulate the current configuration
  function update() {
    if (!S.base) return; const c = S.cfg;
    $('#depthv').textContent = c.depth + '%'; $('#vvv').textContent = c.vv === 0 ? 'simultaneous' : c.vv > 0 ? `LV +${c.vv} ms` : `RV +${-c.vv} ms`;
    const s = sav(); $('#syncv').textContent = !(S.base.atria && S.base.av) ? 'n/a' : c.sync > 0 ? `${c.sync} ms · AV ${Math.round(s)} ms` : 'off · AV 100 ms';
    $('#d12v').textContent = c.d12 + ' ms'; $('#mppbox').hidden = !c.mpp;
    S.cur = S.M.run(S.base, Object.assign({}, c, { sav: s != null ? s : 100, intrinsic: s != null }));
    render();
  }
  function render() {
    const r = S.cur, c = S.cfg, paced = c.mode === 'biv' || c.mode === 'lv', cath = r.E[c.vec.split('-')[0]];
    $('#sQ').textContent = Math.round(r.st.qrs) + ' ms';
    const d = Math.round(r.st.qrs - S.intr.st.qrs); $('#sD').textContent = c.mode === 'intrinsic' ? '–' : (d > 0 ? '+' : '') + d + ' ms';
    $('#sR').textContent = paced ? Math.min(100, Math.round(100 * S.Trv[cath.node] / S.rvq)) + '%' : '–';
    $('#sS').textContent = Math.round(r.st.sd) + ' ms';
    $('#where').textContent = paced ? `${c.vec.split('-')[0]} · ${CM.segName(cath.th, cath.zn)}` + (c.mpp ? ` + ${c.vec2.split('-')[0]} · ${CM.segName(r.E[c.vec2.split('-')[0]].th, r.E[c.vec2.split('-')[0]].zn)}` : '') : '';
    if (c.mpp) { const a = c.vec.split('-')[0], b = c.vec2.split('-')[0], mm = Math.abs(r.E[a].s - r.E[b].s); $('#mppnote').textContent = a === b ? 'LV1 and LV2 share a cathode' : mm < 30 ? `Cathodes ${Math.round(mm)} mm apart (< 30 mm)` : ''; } else $('#mppnote').textContent = '';
    drawPicks(); drawEye();
    if (S.view === 'ecg') drawECG(); else if (S.view === 'map') { draw3D(); drawBull(); } else drawHeat();
  }
  const custom = () => { S.pick = -1; };

  // ------------------------------------------------------------------ colours
  const STOPS = [[0x93, 0xa2, 0x9b], [0xdd, 0xd7, 0x8d], [0xdc, 0xbf, 0x85], [0x8b, 0x63, 0x5c]];
  const rampA = f => { f = Math.max(0, Math.min(1, f)) * 3; const i = Math.min(2, Math.floor(f)), t = f - i, a = STOPS[i], b = STOPS[i + 1]; return a.map((x, k) => Math.round(x + (b[k] - x) * t)); };
  const rgb = a => `rgb(${a[0]},${a[1]},${a[2]})`, ramp = f => rgb(rampA(f));
  const DIV = f => { f = Math.max(-1, Math.min(1, f)); const n = [0xdd, 0xd7, 0x8d], e = f < 0 ? [0x6f, 0x9a, 0x8c] : [0x8b, 0x50, 0x48], t = Math.abs(f); return rgb(n.map((x, k) => Math.round(x + (e[k] - x) * t))); };
  const TERR = { rv: '#dcbf85', lv1: '#93a29b', lv2: '#6f8f9a', intr: '#8b635c' }, TNAME = { rv: 'RV lead', lv1: 'LV1', lv2: 'LV2', intr: 'Intrinsic' };

  // ------------------------------------------------------------------ standard 12-lead (3 × 4 at 2.5 s + lead II rhythm strip)
  function drawECG() {
    const cv = $('#ecg'), cont = cv.parentElement.clientWidth, totMM = 262, px = Math.max(3.6, cont / totMM), W = Math.round(totMM * px), rowMM = 25, Hh = Math.round((rowMM * 4 + 6) * px), dpr = devicePixelRatio || 1;
    cv.width = W * dpr; cv.height = Hh * dpr; cv.style.width = W + 'px'; cv.style.height = Hh + 'px';
    const x = cv.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0); x.fillStyle = '#151210'; x.fillRect(0, 0, W, Hh);
    for (let i = 0; i * px <= W; i++) { x.strokeStyle = i % 5 ? 'rgba(139,99,92,.17)' : 'rgba(139,99,92,.42)'; x.lineWidth = 1; x.beginPath(); x.moveTo(Math.round(i * px) + .5, 0); x.lineTo(Math.round(i * px) + .5, Hh); x.stroke(); }
    for (let i = 0; i * px <= Hh; i++) { x.strokeStyle = i % 5 ? 'rgba(139,99,92,.17)' : 'rgba(139,99,92,.42)'; x.beginPath(); x.moveTo(0, Math.round(i * px) + .5); x.lineTo(W, Math.round(i * px) + .5); x.stroke(); }
    const L = S.cur.r.ecg.leads, nb = S.cur.r.ecg.nb, RR = Math.round(60000 / (S.base.hr || 70)), off = 250;
    const val = (nm, t) => { let v = 0; const a = L[nm]; for (let k = Math.max(0, Math.floor((t - off - nb) / RR)); ; k++) { const u = t - off - k * RR; if (u < 0) break; if (u < nb) v += a[u]; } return v; };
    const left = 10 * px, rows = [['I', 'aVR', 'V1', 'V4'], ['II', 'aVL', 'V2', 'V5'], ['III', 'aVF', 'V3', 'V6']];
    const row = (ri, segs) => { const oy = (ri * rowMM + 15) * px; x.strokeStyle = '#ddd78d'; x.lineWidth = 1.3; x.beginPath();
      x.moveTo(2 * px, oy); x.lineTo(3 * px, oy); x.lineTo(3 * px, oy - 10 * px); x.lineTo(8 * px, oy - 10 * px); x.lineTo(8 * px, oy); x.lineTo(left, oy); x.stroke();
      segs.forEach(([nm, ts, te]) => { const X = t => left + t / 40 * px; x.strokeStyle = '#ddd78d'; x.beginPath();
        for (let t = ts; t <= te; t += 2) { const y = oy - val(nm, t) * 10 * px; t === ts ? x.moveTo(X(t), y) : x.lineTo(X(t), y); } x.stroke();
        x.fillStyle = '#f8ead3'; x.font = '600 12px system-ui,sans-serif'; x.fillText(nm, X(ts) + 3, oy - 11 * px);
        if (ts > 0) { x.strokeStyle = 'rgba(248,234,211,.7)'; x.beginPath(); x.moveTo(X(ts), oy - 3 * px); x.lineTo(X(ts), oy + 3 * px); x.stroke(); } }); };
    rows.forEach((r, ri) => row(ri, r.map((nm, ci) => [nm, ci * 2500, ci * 2500 + 2500]))); row(3, [['II', 0, 10000]]);
    x.fillStyle = '#aca392'; x.font = '11px system-ui,sans-serif'; x.textAlign = 'right'; x.fillText(`25 mm/s · 10 mm/mV · ${Math.round(S.base.hr || 70)} bpm`, W - 6, Hh - 6); x.textAlign = 'left';
  }

  // ------------------------------------------------------------------ 3D (point cloud of the ventricular surface)
  let yaw = 0.85, pitch = 0.2; const V3 = { pts: null, cen: [0, 0, 0] };
  function prep3D() { const H = S.H, A = H.A, p = []; for (const i of S.M.VN) if (H.nbr[i].length < 22) p.push(i); V3.pts = p;
    const c = [0, 0, 0]; for (const i of p) for (let k = 0; k < 3; k++) c[k] += H.pos[3 * i + k] / p.length; V3.cen = c; }
  function proj(q, W, Hh, sc) { // engine frame: x patient left, y superior, z anterior; viewer in front
    const x = q[0] - V3.cen[0], y = q[1] - V3.cen[1], z = q[2] - V3.cen[2];
    const x1 = x * Math.cos(yaw) - z * Math.sin(yaw), z1 = x * Math.sin(yaw) + z * Math.cos(yaw);
    const y2 = y * Math.cos(pitch) - z1 * Math.sin(pitch), z2 = y * Math.sin(pitch) + z1 * Math.cos(pitch);
    return [W / 2 + x1 * sc, Hh / 2 - y2 * sc, z2];
  }
  function tRange() { let a = Infinity, b = -Infinity; const at = S.cur.at; for (const i of S.M.VN) { const t = at[i]; if (!isFinite(t)) continue; if (t < a) a = t; if (t > b) b = t; } return [a, b]; }
  function colourOf(i, tr) {
    const at = S.cur.at, t = at[i];
    if (S.playT != null && !(t <= S.playT)) return '#2e2a26';
    if (S.mapmode === 'fus' && S.cur.terr) { const k = S.cur.terr[i]; return k === 255 ? '#3a3530' : TERR[S.cur.kinds[k]]; }
    if (S.mapmode === 'delta') return DIV(((t - S.cur.t0) - (S.intr.at[i] - S.intr.st.vmin)) / 70);
    const f = (t - tr[0]) / (tr[1] - tr[0]), c = rampA(f), iso = Math.floor((t - tr[0]) / 10) % 2 ? 0.9 : 1; return rgb(c.map(v => Math.round(v * iso)));
  }
  function draw3D() {
    const cv = $('#v3'), W = cv.clientWidth, Hh = cv.clientHeight, dpr = devicePixelRatio || 1; cv.width = W * dpr; cv.height = Hh * dpr;
    const x = cv.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0); x.clearRect(0, 0, W, Hh);
    const H = S.H, sc = Math.min(W, Hh) / 130, tr = tRange(), ps = Math.max(2.4, sc * 3.0);
    const P = V3.pts.map(i => { const q = proj([H.pos[3 * i], H.pos[3 * i + 1], H.pos[3 * i + 2]], W, Hh, sc); return [q[0], q[1], q[2], i]; }).sort((a, b) => a[2] - b[2]);
    let zl = Infinity, zh = -Infinity; for (const p of P) { zl = Math.min(zl, p[2]); zh = Math.max(zh, p[2]); }
    for (const [px, py, pz, i] of P) { x.globalAlpha = 0.5 + 0.5 * (pz - zl) / (zh - zl || 1); x.fillStyle = colourOf(i, tr); x.fillRect(px - ps / 2, py - ps / 2, ps, ps); }
    x.globalAlpha = 1;
    const zMid = (zl + zh) / 2; // segments on the far side of the heart are drawn faint
    const line = (pts, col, w, dash) => { x.strokeStyle = col; x.lineWidth = w; x.setLineDash(dash || []); let q0 = null;
      for (const p of pts) { const q = proj(p, W, Hh, sc); if (q0) { x.globalAlpha = (q[2] + q0[2]) / 2 < zMid - 8 ? 0.22 : 1; x.beginPath(); x.moveTo(q0[0], q0[1]); x.lineTo(q[0], q[1]); x.stroke(); } q0 = q; }
      x.globalAlpha = 1; x.setLineDash([]); };
    for (const k in S.M.PATHS) line(S.M.PATHS[k].map(p => p.p), 'rgba(96,120,150,.9)', 1.4);
    const c = S.cfg, P0 = S.M.PATHS[c.branch], E = S.cur.E; line(P0.filter(p => p.s <= E.D1.s).map(p => p.p).concat([E.D1.p]), '#f8ead3', 2.4);
    const rvp = S.M.npos(S.M.rv), top = S.M.rvCoil.map((v, k) => k === 1 ? v + 70 : v); line([top, S.M.rvCoil, rvp], '#dcbf85', 2, [4, 3]);
    const dot = (p, r, fill, lab) => { const q = proj(p, W, Hh, sc); x.fillStyle = fill; x.strokeStyle = '#fff'; x.lineWidth = 1.3; x.beginPath(); x.arc(q[0], q[1], r, 0, 7); x.fill(); x.stroke(); if (lab) { x.fillStyle = '#fff'; x.font = '10px system-ui,sans-serif'; x.fillText(lab, q[0] + 6, q[1] - 4); } };
    dot(rvp, 4, '#dcbf85', 'RV');
    const cats = [c.vec.split('-')[0], c.mpp ? c.vec2.split('-')[0] : null];
    for (const n of ['P4', 'M3', 'M2', 'D1']) dot(E[n].p, cats.includes(n) && c.mode !== 'rv' && c.mode !== 'intrinsic' ? 5 : 3.5, cats.includes(n) ? '#fff' : '#8b635c', n);
  }
  { let drag = null; const cv = $('#v3');
    cv.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); });
    cv.addEventListener('pointermove', e => { if (!drag) return; yaw += (e.clientX - drag[0]) * 0.01; pitch = Math.max(-1.4, Math.min(1.4, pitch + (e.clientY - drag[1]) * 0.01)); drag = [e.clientX, e.clientY]; draw3D(); });
    cv.addEventListener('pointerup', () => { drag = null; }); }

  // ------------------------------------------------------------------ LV bullseye: apex centre, base rim; AHA orientation (anterior top, septum left)
  const ANCH = [[60, 30], [114, 90], [144, 150], [181, 210], [248, 270], [337, 330], [420, 390]]; // mesh theta -> bullseye angle
  function bAngle(th) { let t = th < 60 ? th + 360 : th; for (let k = 1; k < ANCH.length; k++) if (t <= ANCH[k][0]) { const [a0, b0] = ANCH[k - 1], [a1, b1] = ANCH[k]; return b0 + (t - a0) / (a1 - a0) * (b1 - b0); } return t; }
  const NA = 72, NZ = 30; let BINS = null;
  function prepBull() { BINS = Array.from({ length: NA * NZ }, () => []); for (const i of S.M.LVN) { const a = ((bAngle(S.M.TH[i]) % 360) + 360) % 360, j = Math.floor(a / 360 * NA) % NA, z = Math.min(NZ - 1, Math.floor(S.H.A.zn[i] / 100 * NZ)); BINS[z * NA + j].push(i); }
    for (let z = 0; z < NZ; z++) for (let j = 0; j < NA; j++) if (!BINS[z * NA + j].length) for (let d = 1; d < NA; d++) { const o = BINS[z * NA + (j + d) % NA]; if (o.length) { BINS[z * NA + j] = o; break; } } }
  function drawBull() {
    const cv = $('#bull'), W = cv.clientWidth, Hh = W, dpr = devicePixelRatio || 1; cv.width = W * dpr; cv.height = Hh * dpr; cv.style.height = Hh + 'px';
    const x = cv.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0); x.clearRect(0, 0, W, Hh);
    const cx = W / 2, cy = Hh / 2, R = W / 2 - 22, tr = tRange(), col = new Array(NA * NZ), ter = new Int16Array(NA * NZ).fill(-1);
    for (let n = 0; n < NA * NZ; n++) { const L = BINS[n]; if (!L.length) continue;
      if (S.mapmode === 'fus' && S.cur.terr) { const cnt = {}; for (const i of L) cnt[S.cur.terr[i]] = (cnt[S.cur.terr[i]] || 0) + 1; const k = +Object.entries(cnt).sort((a, b) => b[1] - a[1])[0][0]; ter[n] = k; col[n] = k === 255 ? '#3a3530' : TERR[S.cur.kinds[k]]; }
      else { let s = 0, m = 0; for (const i of L) { s += S.cur.at[i]; m += S.intr.at[i]; } s /= L.length; m /= L.length;
        col[n] = S.playT != null && !(s <= S.playT) ? '#2e2a26' : S.mapmode === 'delta' ? DIV(((s - S.cur.t0) - (m - S.intr.st.vmin)) / 70) : (() => { const c = rampA((s - tr[0]) / (tr[1] - tr[0])), iso = Math.floor((s - tr[0]) / 10) % 2 ? 0.9 : 1; return rgb(c.map(v => Math.round(v * iso))); })(); } }
    const st = 2;
    for (let py = 0; py < Hh; py += st) for (let px = 0; px < W; px += st) { const dx = px - cx, dy = py - cy, r = Math.hypot(dx, dy); if (r > R) continue;
      const a = ((Math.atan2(-dy, dx) * 180 / Math.PI) + 360) % 360, j = Math.floor(a / 360 * NA) % NA, z = Math.min(NZ - 1, Math.floor((r / R) * NZ)), n = z * NA + j; if (!col[n]) continue;
      let c = col[n]; if (S.mapmode === 'fus' && ter[n] >= 0 && (ter[z * NA + (j + 1) % NA] !== ter[n] || (z + 1 < NZ && ter[(z + 1) * NA + j] !== ter[n]))) c = '#ffffff';
      x.fillStyle = c; x.fillRect(px, py, st, st); }
    x.strokeStyle = 'rgba(14,13,12,.55)'; x.lineWidth = 1; [1 / 3, 2 / 3].forEach(f => { x.beginPath(); x.arc(cx, cy, R * f, 0, 7); x.stroke(); });
    const c = S.cfg, cats = [c.vec.split('-')[0], c.mpp ? c.vec2.split('-')[0] : null];
    for (const n of ['P4', 'M3', 'M2', 'D1']) { const e = S.cur.E[n], r = R * Math.min(1, e.zn / 100), a = bAngle(e.th) * Math.PI / 180, X = cx + r * Math.cos(a), Y = cy - r * Math.sin(a), on = cats.includes(n);
      x.fillStyle = on ? '#fff' : '#0e0d0c'; x.strokeStyle = '#fff'; x.lineWidth = 1.4; x.beginPath(); x.arc(X, Y, on ? 5 : 3.5, 0, 7); x.fill(); x.stroke(); x.fillStyle = '#fff'; x.font = '10px system-ui,sans-serif'; x.fillText(n, X + 6, Y - 4); }
    x.fillStyle = '#aca392'; x.font = '11px system-ui,sans-serif'; x.textAlign = 'center'; x.fillText('Anterior', cx, 13); x.fillText('Inferior', cx, Hh - 4);
    x.save(); x.translate(11, cy); x.rotate(-Math.PI / 2); x.fillText('Septal', 0, 0); x.restore(); x.save(); x.translate(W - 7, cy); x.rotate(Math.PI / 2); x.fillText('Lateral', 0, 0); x.restore(); x.textAlign = 'left';
    const lg = $('#mapleg');
    if (S.mapmode === 'fus' && S.cur.share) lg.innerHTML = S.cur.share.map(s => `<span class="sw"><s style="background:${TERR[s.kind]}"></s>${TNAME[s.kind]} ${Math.round(s.frac * 100)}%</span>`).join('') + '<span class="sw"><s style="background:#fff"></s>Fusion line</span>';
    else if (S.mapmode === 'delta') lg.innerHTML = '<span>Earlier</span><i style="background:linear-gradient(90deg,#6f9a8c,#ddd78d,#8b5048)"></i><span>Later than intrinsic</span>';
    else lg.innerHTML = `<span>0 ms</span><i></i><span>${Math.round(tr[1] - tr[0])} ms · 10 ms isochrones</span>`;
  }
  $('#play').onclick = () => { const t0 = performance.now(), tr = tRange(), dur = 2600; const step = now => { S.playT = tr[0] - 2 + (now - t0) / dur * (tr[1] - tr[0] + 8); if (S.playT > tr[1] + 5) { S.playT = null; draw3D(); drawBull(); return; } draw3D(); drawBull(); requestAnimationFrame(step); }; requestAnimationFrame(step); };

  // ------------------------------------------------------------------ pacing-site heatmap (LV free wall, unrolled: anterior left, posterior right)
  const HT = [], HZ = []; for (let t = 140; t >= -150; t -= 10) HT.push(t); for (let z = 95; z >= 10; z -= 5) HZ.push(z);
  async function computeHeat() {
    const key = S.gen + ':' + sav(); if (S.heat && S.heatKey === key) return; S.heatKey = key;
    const cache = new Map(), g = { qrs: [], sd: [], rld: [] }, s = sav(); let n = 0;
    for (const z of HZ) { const rq = [], rs = [], rr = []; for (const t of HT) { const node = S.M.nearestEpi(t, z); if (!cache.has(node)) cache.set(node, S.M.quick(S.base, [node], null, s)); const q = cache.get(node); rq.push(q.qrs); rs.push(q.sd); rr.push(Math.min(100, 100 * S.Trv[node] / S.rvq)); }
      g.qrs.push(rq); g.sd.push(rs); g.rld.push(rr); progress(++n / HZ.length); await yieldUI(); }
    S.heat = g; progress(1);
  }
  function grid(k) { const H = S.heat; if (k === 'rld') return H.rld.map(r => r.map(v => -v)); if (k !== 'comp') return H[k];
    const z = a => { const f = a.flat(), m = f.reduce((x, y) => x + y) / f.length, sd = Math.sqrt(f.reduce((x, y) => x + (y - m) ** 2, 0) / f.length) || 1; return a.map(r => r.map(v => (v - m) / sd)); };
    const A = z(H.qrs), B = z(H.sd); return A.map((r, i) => r.map((v, j) => (v + B[i][j]) / 2)); }
  let HB = null;
  async function drawHeat() {
    const cv = $('#heat'), W = cv.clientWidth, Hh = Math.round(W * 0.6), dpr = devicePixelRatio || 1; cv.width = W * dpr; cv.height = Hh * dpr; cv.style.height = Hh + 'px';
    const x = cv.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0); x.clearRect(0, 0, W, Hh);
    if (!S.heat) { await computeHeat(); if (S.view !== 'heat') return; return drawHeat(); }
    const G = grid(S.metric), f = G.flat(), mn = Math.min(...f), mx = Math.max(...f), L = 38, T = 10, PW = W - L - 8, PH = Hh - T - 24; HB = { L, T, PW, PH };
    const tx = t => L + (140 - t) / 290 * PW, zy = z => T + (95 - z) / 85 * PH;
    const sample = (t, z) => { const fj = (140 - t) / 10, fi = (95 - z) / 5, j = Math.max(0, Math.min(HT.length - 1.001, fj)), i = Math.max(0, Math.min(HZ.length - 1.001, fi)), j0 = Math.floor(j), i0 = Math.floor(i), a = j - j0, b = i - i0;
      return (G[i0][j0] * (1 - a) + G[i0][j0 + 1] * a) * (1 - b) + (G[i0 + 1][j0] * (1 - a) + G[i0 + 1][j0 + 1] * a) * b; };
    for (let px = 0; px < PW; px += 3) for (let py = 0; py < PH; py += 3) { x.fillStyle = ramp((sample(140 - px / PW * 290, 95 - py / PH * 85) - mn) / (mx - mn || 1)); x.fillRect(L + px, T + py, 3, 3); }
    x.strokeStyle = 'rgba(14,13,12,.45)'; x.lineWidth = 1; [66, 33].forEach(z => { x.beginPath(); x.moveTo(L, zy(z)); x.lineTo(L + PW, zy(z)); x.stroke(); });
    for (const k in S.M.PATHS) { const P = S.M.PATHS[k]; x.strokeStyle = k === S.cfg.branch ? '#f8ead3' : 'rgba(30,22,20,.8)'; x.lineWidth = k === S.cfg.branch ? 2.2 : 1.4; x.beginPath(); P.forEach((p, i) => { const X = tx(Math.max(-150, Math.min(140, p.th))), Y = zy(Math.min(95, p.zn)); i ? x.lineTo(X, Y) : x.moveTo(X, Y); }); x.stroke(); }
    S.picks.forEach(p => { const E = S.M.electrodes(p.cfg), e = E[p.cfg.vec.split('-')[0]]; const X = tx(e.th), Y = zy(Math.min(95, e.zn)); x.fillStyle = '#0e0d0c'; x.beginPath(); x.arc(X, Y, 9, 0, 7); x.fill(); x.fillStyle = '#dcbf85'; x.font = '700 11px system-ui,sans-serif'; x.textAlign = 'center'; x.fillText(p.key, X, Y + 4); x.textAlign = 'left'; });
    const c = S.cfg, cats = [c.vec.split('-')[0], c.mpp ? c.vec2.split('-')[0] : null];
    for (const n of ['P4', 'M3', 'M2', 'D1']) { const e = S.cur.E[n], on = cats.includes(n); x.fillStyle = on ? '#fff' : '#0e0d0c'; x.strokeStyle = '#fff'; x.lineWidth = 1.4; x.beginPath(); x.arc(tx(Math.max(-150, Math.min(140, e.th))), zy(Math.min(95, e.zn)), on ? 4.5 : 3, 0, 7); x.fill(); x.stroke(); }
    x.fillStyle = '#aca392'; x.font = '11px system-ui,sans-serif'; x.textAlign = 'center'; CM.WALLS.forEach(([, s, t]) => x.fillText(s, tx(t), Hh - 6));
    x.textAlign = 'right'; [['Base', 90], ['Mid', 50], ['Apex', 14]].forEach(([s, z]) => x.fillText(s, L - 4, zy(z) + 3)); x.textAlign = 'left';
    const lab = { comp: ['Best', 'Worst'], qrs: [Math.round(mn) + ' ms', Math.round(mx) + ' ms'], sd: [Math.round(mn) + ' ms', Math.round(mx) + ' ms'], rld: [Math.round(-mn) + '%', Math.round(-mx) + '%'] }[S.metric];
    $('#lha').textContent = lab[0]; $('#lhb').textContent = lab[1];
  }
  $('#heat').addEventListener('click', ev => { if (!HB) return; const r = $('#heat').getBoundingClientRect(); moveTo(140 - (ev.clientX - r.left - HB.L) / HB.PW * 290, 95 - (ev.clientY - r.top - HB.T) / HB.PH * 85); });
  function moveTo(th, zn) { // nearest point on any vein; the active cathode goes there
    let best = null; const off = { D1: 0 }, M = CM.MODELS[S.cfg.model]; const co = S.cfg.vec.split('-')[0], od = co === 'D1' ? 0 : M[co];
    for (const k in S.M.PATHS) for (let d = 0; d <= 100; d += 5) { const E = S.M.electrodes(Object.assign({}, S.cfg, { branch: k, depth: d })), e = E[co]; if (e.trunk) continue; const dd = ((e.th - th) / 30) ** 2 + ((e.zn - zn) / 12) ** 2; if (!best || dd < best.dd) best = { dd, k, d }; }
    if (!best) return; Object.assign(S.cfg, { branch: best.k, depth: best.d }); custom(); syncControls(); update();
  }

  // ------------------------------------------------------------------ OPSITE 2 segments (basal and mid × 5 walls + apex; Oddone et al. 2017)
  const EYE = []; ['Basal', 'Mid'].forEach((lv, ri) => CM.WALLS.forEach(([w, s, t], ci) => EYE.push({ lv, w, s, th: t, zn: ri ? 50 : 82, x: 12 + ci * 55.5, y: 8 + ri * 58, wd: 53, h: 55 })));
  EYE.push({ lv: 'Apical', w: 'Apical', s: 'Apical', th: 30, zn: 20, x: 12, y: 124, wd: 275, h: 52 });
  function segMetrics() { const s = sav(); return EYE.map(e => { const n = S.M.nearestEpi(e.th, e.zn); return { q: S.M.quick(S.base, [n], null, s), rld: Math.min(100, 100 * S.Trv[n] / S.rvq) }; }); }
  function drawEye() {
    const sv = $('#eye'); if (!S.seg) { sv.innerHTML = ''; return; } const q = S.seg.map(m => m.q.qrs), mn = Math.min(...q), mx = Math.max(...q), c = S.cfg, ca = S.cur.E[c.vec.split('-')[0]];
    const cs = c.mode === 'biv' || c.mode === 'lv' ? CM.segName(ca.th, ca.zn) : '';
    sv.innerHTML = '<rect x="6" y="2" width="287" height="180" rx="90" ry="40" fill="none" stroke="#312e29"/>' + EYE.map((e, i) => { const m = S.seg[i], nm = e.lv === 'Apical' ? 'Apical' : e.lv + ' ' + e.w.toLowerCase(), on = nm === cs;
      return `<g data-i="${i}" style="cursor:pointer" role="button" aria-label="${nm}"><rect x="${e.x}" y="${e.y}" width="${e.wd}" height="${e.h}" rx="6" fill="${ramp((m.q.qrs - mn) / (mx - mn || 1))}" stroke="${on ? '#fff' : '#0e0d0c'}" stroke-width="${on ? 2.5 : 1}"/>
      <text x="${e.x + e.wd / 2}" y="${e.y + 15}" text-anchor="middle" font-size="10" fill="#141311" font-weight="600">${e.lv === 'Apical' ? '' : e.lv[0] + ' '}${e.s}</text>
      <text x="${e.x + e.wd / 2}" y="${e.y + 32}" text-anchor="middle" font-size="12" fill="#141311" font-weight="700">${Math.round(m.q.qrs)}</text>
      <text x="${e.x + e.wd / 2}" y="${e.y + 46}" text-anchor="middle" font-size="9.5" fill="#141311">${Math.round(m.rld)}%</text></g>`; }).join('');
    sv.querySelectorAll('g').forEach(g => g.onclick = () => { const e = EYE[+g.dataset.i]; moveTo(e.th, e.zn); });
  }

  // ------------------------------------------------------------------ controls
  const fill = (sel, items) => { $(sel).innerHTML = items.map(([v, t]) => `<option value="${esc(v)}">${esc(t)}</option>`).join(''); };
  fill('#model', Object.entries(CM.MODELS).map(([k, m]) => [k, m.name])); fill('#branch', Object.entries(CM.BRANCHES).map(([k, b]) => [k, b.name]));
  fill('#vec', CM.VECS.map(v => [v, v.replace('-', ' → ')])); fill('#vec2', CM.VECS.map(v => [v, v.replace('-', ' → ')]));
  function syncControls() { const c = S.cfg; for (const k of ['model', 'branch', 'depth', 'vec', 'vec2', 'vv', 'sync', 'd12']) $('#' + k).value = c[k]; $('#mpp').checked = c.mpp;
    $('#mode').querySelectorAll('button').forEach(b => b.classList.toggle('on', b.dataset.m === c.mode)); }
  for (const k of ['model', 'branch', 'vec', 'vec2']) $('#' + k).addEventListener('change', e => { S.cfg[k] = e.target.value; custom(); update(); });
  for (const k of ['depth', 'vv', 'd12']) $('#' + k).addEventListener('input', e => { S.cfg[k] = +e.target.value; custom(); update(); });
  $('#sync').addEventListener('input', e => { S.cfg.sync = +e.target.value; custom(); update(); });
  $('#sync').addEventListener('change', () => { S.heat = null; if (S.base) { const s = sav(); S.seg = segMetrics(); S.picks.forEach(p => { const E = S.M.electrodes(p.cfg), ns = [E[p.cfg.vec.split('-')[0]].node]; if (p.cfg.mpp) ns.push(E[p.cfg.vec2.split('-')[0]].node); p.q = S.M.quick(S.base, ns, [0, p.cfg.d12 || 5], s); }); render(); } });
  $('#mpp').addEventListener('change', e => { S.cfg.mpp = e.target.checked; custom(); update(); });
  $('#mode').querySelectorAll('button').forEach(b => b.onclick = () => { S.cfg.mode = b.dataset.m; syncControls(); custom(); update(); });
  $('#tabs').querySelectorAll('button').forEach(b => b.onclick = () => { $('#tabs').querySelectorAll('button').forEach(o => o.classList.toggle('on', o === b)); S.view = b.dataset.v;
    document.querySelectorAll('.view').forEach(v => v.classList.toggle('on', v.id === 'v-' + S.view)); if (S.cur) render(); });
  $('#mapmode').querySelectorAll('button').forEach(b => b.onclick = () => { $('#mapmode').querySelectorAll('button').forEach(o => o.classList.toggle('on', o === b)); S.mapmode = b.dataset.m; draw3D(); drawBull(); });
  $('#metric').querySelectorAll('button').forEach(b => b.onclick = () => { $('#metric').querySelectorAll('button').forEach(o => o.classList.toggle('on', o === b)); S.metric = b.dataset.k; drawHeat(); });
  { let rt; addEventListener('resize', () => { clearTimeout(rt); rt = setTimeout(() => { if (S.cur) render(); }, 150); }); }

  // ------------------------------------------------------------------ the shared EKG (same upload, samples and consent as the other pages)
  function consentOK() { try { return localStorage.getItem('conductionsim-consent') === '1'; } catch (e) { return !!S.consent; } }
  function askConsent() { return new Promise(res => { const d = $('#consent'); d.hidden = false; $('#consent-ok').focus();
    const done = ok => { d.hidden = true; if (ok) { S.consent = true; try { localStorage.setItem('conductionsim-consent', '1'); } catch (e) {} } res(ok); };
    $('#consent-ok').onclick = () => done(true); $('#consent-no').onclick = () => done(false); }); }
  async function renderImage(file) { const url = URL.createObjectURL(file), img = new Image(); img.src = url; await img.decode();
    const sc = Math.min(1, 2400 / img.naturalWidth), c = document.createElement('canvas'); c.width = Math.round(img.naturalWidth * sc); c.height = Math.round(img.naturalHeight * sc);
    const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height); x.drawImage(img, 0, 0, c.width, c.height); URL.revokeObjectURL(url); return c; }
  let pdfjs = null;
  async function renderPdf(file) { const base = new URL('vendor/pdfjs/', document.baseURI).href;
    if (!pdfjs) { pdfjs = await import(base + 'pdf.min.js'); pdfjs.GlobalWorkerOptions.workerSrc = base + 'pdf.worker.min.js'; }
    const doc = await pdfjs.getDocument({ data: new Uint8Array(await file.arrayBuffer()), isEvalSupported: false, standardFontDataUrl: base + 'standard_fonts/', wasmUrl: base + 'wasm/' }).promise;
    const page = await doc.getPage(1), v0 = page.getViewport({ scale: 1 }), vp = page.getViewport({ scale: Math.min(4, 2200 / Math.max(v0.width, v0.height)) });
    const c = document.createElement('canvas'); c.width = Math.round(vp.width); c.height = Math.round(vp.height);
    const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height); await page.render({ canvasContext: x, viewport: vp }).promise;
    if (c.height > c.width * 1.15) { const r = document.createElement('canvas'); r.width = c.height; r.height = c.width; const rx = r.getContext('2d'); rx.translate(r.width, 0); rx.rotate(Math.PI / 2); rx.drawImage(c, 0, 0); return r; }
    return c; }
  let tnPromise = null; const tnCache = new Map();
  function traceNetReady() { if (typeof TraceNet === 'undefined') return Promise.resolve(false); if (!tnPromise) tnPromise = TraceNet.load(new URL('model/', document.baseURI).href).then(() => true).catch(() => false); return tnPromise; }
  function netMaskCached(img, pxPerMm) { const d = img.data; let h = 0; for (let i = 0; i < d.length; i += 4093) h = (h * 31 + d[i]) | 0;
    const key = img.width + 'x' + img.height + '@' + pxPerMm.toFixed(2) + '#' + h; if (!tnCache.has(key)) { if (tnCache.size > 4) tnCache.clear(); tnCache.set(key, TraceNet.maskFor(img, pxPerMm)); } return tnCache.get(key); }
  async function analyse(label) {
    const c = S.img; if (!c) return; setStatus('Reading the traces…'); progress(0.02); await yieldUI();
    const im = c.getContext('2d').getImageData(0, 0, c.width, c.height); let D, m;
    try { D = DG.digitize(im, { speed: 25 }); m = DG.measure(D); } catch (err) { progress(1); setStatus('Could not read the traces: ' + esc(err.message), true); return; }
    if (!S.sampleName && await traceNetReady()) { try { const D2 = DG.digitize(im, { speed: 25, traceMask: netMaskCached }); if (D2.traceSource === 'net') { const m2 = DG.measure(D2); if (m2.ok && (!m.ok || Math.abs(m2.nBeats - m.nBeats) > 1)) { D = D2; m = m2; } } } catch (e) { /* keep the first reading */ } }
    if (!m.ok) { progress(1); setStatus('Could not find usable lead traces — open the EKG in the Simulator to adjust the layout.', true); return; }
    const out = IP.interpret(m), sc = out.scenario; shareMedians(m, label);
    setStatus('Fitting the model to the EKG…'); progress(0.1);
    const f = await fit(sc, m);
    const b = { e: f.e, orient: f.orient, hr: sc.hr || m.hr || 70, atria: !['af', 'afl'].includes(sc.rhythm), av: !NOAV.includes(sc.rhythm), label };
    try { sessionStorage.setItem('conductionsim-model', JSON.stringify({ src: S.srcT, label, rhythm: sc.rhythm, hr: b.hr, e: b.e, orient: b.orient, t: Date.now() })); } catch (e) { /* storage unavailable */ }
    await setBase(b);
  }
  function shareMedians(m, label) { try { const r4 = a => Array.from(a, v => Math.round(v * 1e4) / 1e4), L = {}; for (const k of LEADS) if (m.med[k]) L[k] = r4(m.med[k].sig);
    sessionStorage.setItem('conductionsim-ekg', JSON.stringify({ kind: 'measured', label, fs: m.fs, on: m.on, off: m.off, hr: m.hr, qrs: m.qrs, nBeats: m.nBeats, pr: m.pr, qtc: m.qtc, L, t: Date.now() })); } catch (e) { /* storage unavailable */ } }
  async function handleFile(file) {
    if (!consentOK() && !(await askConsent())) return;
    S.sampleName = null; traceNetReady(); setStatus('Reading ' + esc(file.name) + ' …');
    let c; try { c = /pdf$/i.test(file.type) || /\.pdf$/i.test(file.name) ? await renderPdf(file) : await renderImage(file); } catch (err) { setStatus('Could not open the file: ' + esc(err.message), true); return; }
    S.img = c; $('#sel-sample').value = ''; S.srcT = SH.save({ kind: 'upload', name: file.name, img: SH.toJPEG(c) }); analyse(file.name);
  }
  async function loadSample(name, label, restoring) {
    setStatus('Loading…');
    try { const r = await fetch('samples/' + name + '.png'), bmp = await createImageBitmap(await r.blob()), c = document.createElement('canvas'); c.width = bmp.width; c.height = bmp.height; c.getContext('2d').drawImage(bmp, 0, 0);
      S.img = c; S.sampleName = label; if (!restoring) S.srcT = SH.save({ kind: 'sample', name, label }); await analyse('Sample: ' + label); }
    catch (e) { setStatus('Could not load the sample: ' + esc(e.message), true); }
  }
  async function restore() {
    const s = SH.read(); S.srcT = s ? s.t : 0; const mo = readModel();
    if (mo && s && (mo.src === s.t || Math.abs((mo.t || 0) - s.t) < 4000)) {
      if (s.kind === 'sample') $('#sel-sample').value = s.name;
      return setBase({ e: mo.e, orient: mo.orient, hr: mo.hr || 70, atria: !['af', 'afl'].includes(mo.rhythm), av: !NOAV.includes(mo.rhythm), label: mo.label || 'EKG from the Simulator' });
    }
    if (s && s.kind === 'sample') { $('#sel-sample').value = s.name; return loadSample(s.name, s.label, true); }
    if (s && s.kind === 'upload' && s.img) { try { S.img = await SH.toCanvas(s.img); S.sampleName = null; return analyse(s.name || 'Uploaded EKG'); } catch (e) { /* fall through */ } }
    return setBase(demoBase());
  }
  $('#file').addEventListener('change', e => { const f = e.target.files[0]; if (f) handleFile(f); e.target.value = ''; });
  $('#sel-sample').addEventListener('change', e => { const v = e.target.value; if (v) loadSample(v, e.target.selectedOptions[0].textContent); });
  { let dc = 0; addEventListener('dragenter', e => { e.preventDefault(); dc++; $('#drop').classList.add('on'); }); addEventListener('dragleave', () => { if (--dc <= 0) { dc = 0; $('#drop').classList.remove('on'); } });
    addEventListener('dragover', e => e.preventDefault()); addEventListener('drop', e => { e.preventDefault(); dc = 0; $('#drop').classList.remove('on'); const f = e.dataTransfer.files[0]; if (f) handleFile(f); }); }
  addEventListener('pageshow', e => { if (!e.persisted || !S.H) return; const s = SH.read(); if ((s ? s.t : 0) !== S.srcT) restore(); });

  (async () => {
    setStatus('Loading the heart model…');
    try { const A = await loadAssets(); S.H = HE.create(A); calibrate(); S.M = CM.create(HE, S.H); prep3D(); prepBull(); await restore(); }
    catch (err) { setStatus('Could not start: ' + esc(err.message), true); console.error(err); }
  })();
})();
