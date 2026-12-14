// VCG page: a 12-lead EKG -> Frank X, Y, Z (Kors regression) shown as loops in the front, transverse and lateral planes
// and in 3D inside the torso and heart, stretched along time from base to apex. Uses the simulator's reader
// (digitizer.js, tracenet.js, interpret.js). The loaded EKG is shared with the other pages (ekgshare.js).
(function () {
  'use strict';
  const $ = s => document.querySelector(s);
  const DG = window.ECGDigitizer, IP = window.ECGInterpret, VM = window.VCGMath, SH = window.EKGShare;
  const LEADS = ['I', 'II', 'III', 'aVR', 'aVL', 'aVF', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'], D2R = Math.PI / 180;
  // site palette: khaki #ddd78d (traces) · tan #dcbf85 · rosewood #8b635c · taupe #60594d · sage #93a29b
  const TRACE = '#ddd78d', SEL = '#f8ead3', PER = '#aca392';
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

  // Valdés curves (Bermejo Valdés 2026): the 16 orthogonal lead pairs of the idealized 12-lead geometry, drawn as
  // A(t)·u_A + B(t)·u_B so each sits in its own plane in the chest (x left, y inferior, z anterior)
  const fr2 = a => ({ x: Math.cos(a * D2R), y: Math.sin(a * D2R), z: 0 }), pr2 = a => ({ x: Math.cos(a * D2R), y: 0, z: Math.sin(a * D2R) });
  const U = { I: fr2(0), II: fr2(60), III: fr2(120), aVR: fr2(-150), aVL: fr2(-30), aVF: fr2(90), V1: pr2(120), V2: pr2(90), V3: pr2(75), V4: pr2(60), V5: pr2(30), V6: pr2(0) };
  const PAIRS = [['I', 'aVF'], ['II', 'aVL'], ['III', 'aVR'], ['V1', 'V5'], ['V2', 'V6'], ['aVF', 'V1'], ['aVF', 'V2'], ['aVF', 'V3'], ['aVF', 'V4'], ['aVF', 'V5'], ['aVF', 'V6'], ['V2', 'I'], ['V2', 'II'], ['V2', 'III'], ['V2', 'aVR'], ['V2', 'aVL']];
  const PCOL = ['#93a29b', '#dcbf85', '#c08478', '#b9b19f'];
  const S = { src: null, xyz: null, cur: 0, playing: false, srcT: 0, frank: true, pairs: new Set(), vc: {},
    show: { com: true, P: true, QRS: true, T: true, thorax: true, heart: true, elec: false, stretch: true }, win3: 'qrs',
    v3: { yaw: 36, pitch: 10, spin: 0, zoom: 0.72 }, pz: 1.5625, img: null, dig: null, rowOverride: null, sampleName: null };

  // ------------------------------------------------------------------ meshes (torso units: x left, y inferior, z anterior)
  const MESH = (() => {
    const G = window.VCGMesh; if (!G) return null;
    const dec = (b64, T) => { const s = atob(b64), u = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i); return new T(u.buffer); };
    const mk = o => { const q = dec(o.p, Int16Array), I = dec(o.i, Uint16Array), P = new Float32Array(q.length); for (let i = 0; i < q.length; i++) P[i] = q[i] * 1e-4;
      const nf = I.length / 3, N = new Float32Array(nf * 3);
      for (let f = 0; f < nf; f++) { const a = I[3 * f] * 3, b = I[3 * f + 1] * 3, c = I[3 * f + 2] * 3, ux = P[b] - P[a], uy = P[b + 1] - P[a + 1], uz = P[b + 2] - P[a + 2], vx = P[c] - P[a], vy = P[c + 1] - P[a + 1], vz = P[c + 2] - P[a + 2];
        const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx, l = Math.hypot(nx, ny, nz) || 1; N[3 * f] = nx / l; N[3 * f + 1] = ny / l; N[3 * f + 2] = nz / l; }
      const em = new Map(); for (let f = 0; f < nf; f++) for (let k = 0; k < 3; k++) { const a = I[3 * f + k], b = I[3 * f + (k + 1) % 3], key = a < b ? a * 65536 + b : b * 65536 + a, e = em.get(key); if (e) e.push(f); else em.set(key, [a, b, f]); }
      return { P, I, N, E: [...em.values()], nv: P.length / 3, nf }; };
    const m = G.meta, l = Math.hypot(...m.axis);
    return { torso: mk(G.torso), heart: mk(G.heart), H0: m.H0, base: m.base, apex: m.apex, r: m.radius, ax: { x: m.axis[0] / l, y: m.axis[1] / l, z: m.axis[2] / l }, elec: m.elec };
  })();
  const HAX = MESH.ax;
  function slice(m, ax) { // cross-section through the heart's centre, normal to axis 'x' | 'y' | 'z' (cached)
    m.cuts = m.cuts || {}; if (m.cuts[ax]) return m.cuts[ax];
    const k = { x: 0, y: 1, z: 2 }[ax], v0 = MESH.H0[k], P = m.P, I = m.I, out = [];
    for (let f = 0; f < m.nf; f++) { const pts = [];
      for (let e = 0; e < 3; e++) { const a = I[3 * f + e] * 3, b = I[3 * f + (e + 1) % 3] * 3, da = P[a + k] - v0, db = P[b + k] - v0;
        if ((da < 0) !== (db < 0)) { const t = da / (da - db); pts.push(P[a] + t * (P[b] - P[a]), P[a + 1] + t * (P[b + 1] - P[a + 1]), P[a + 2] + t * (P[b + 2] - P[a + 2])); } }
      if (pts.length === 6) out.push(...pts); }
    return (m.cuts[ax] = out);
  }

  // ------------------------------------------------------------------ canvases
  const PL = {
    F: { title: 'Coronal', r: ['x', 1], d: ['y', 1], lab: { r: 'L', l: 'R', d: 'Inf', u: 'Sup' }, deg: { r: '0°', d: '+90°', l: '±180°', u: '−90°' }, cut: 'z' },
    H: { title: 'Axial', r: ['x', 1], d: ['z', -1], lab: { r: 'L', l: 'R', d: 'Post', u: 'Ant' }, deg: { r: '0°', d: '−90°', l: '±180°', u: '+90°' }, cut: 'y' },
    S: { title: 'Sagittal', r: ['z', 1], d: ['y', 1], lab: { r: 'Ant', l: 'Post', d: 'Inf', u: 'Sup' }, deg: { r: '0°', d: '+90°', l: '±180°', u: '−90°' }, cut: 'x' }
  };
  $('#planes').innerHTML = ['F', 'H', 'S'].map(k => `<div class="cell"><div class="cvw"><canvas data-k="${k}"></canvas><canvas class="ov" data-k="${k}" aria-label="${PL[k].title} plane loop"></canvas><div class="zb"><button class="btn" data-z="-1" aria-label="Zoom out">−</button><button class="btn" data-z="1" aria-label="Zoom in">+</button></div></div></div>`).join('');
  $('#v3w').innerHTML = `<canvas data-k="D3"></canvas><canvas class="ov" data-k="D3" tabindex="0" aria-label="3D loop in the chest; drag to turn"></canvas>`;
  const cells = {};
  for (const k of ['F', 'H', 'S', 'D3']) { const [b, t] = document.querySelectorAll(`canvas[data-k="${k}"]`); cells[k] = { b, t, bx: b.getContext('2d'), tx: t.getContext('2d'), W: 0, H: 0 }; }
  const fit = (el, ctx, W, H) => { const d = Math.min(devicePixelRatio || 1, 2); el.width = Math.round(W * d); el.height = Math.round(H * d); ctx.setTransform(d, 0, 0, d, 0, 0); };
  const ro = new ResizeObserver(() => {
    for (const k in cells) { const c = cells[k], r = c.b.getBoundingClientRect(); c.W = r.width; c.H = r.height; fit(c.b, c.bx, r.width, r.height); fit(c.t, c.tx, r.width, r.height); }
    for (const id of ['xyz', 'l12']) { const b = $('#' + id), t = $('#' + id + '-top'), r = b.getBoundingClientRect(); fit(b, b.getContext('2d'), r.width, r.height); fit(t, t.getContext('2d'), r.width, r.height); }
    redraw(); });
  document.querySelectorAll('.cvw,.v3w,.strip,.l12').forEach(e => ro.observe(e));

  // ------------------------------------------------------------------ beat frame and scale
  function frame() {
    const s = S.src; if (!s) return null;
    const f = s.f, a = Math.max(0, (f.pOn != null ? f.pOn : f.on) - Math.round(0.04 * f.fs)), b = Math.min(f.n - 1, f.tEnd + Math.round(0.04 * f.fs));
    return { f, a, b };
  }
  const waveAt = (f, i) => i >= f.on && i <= f.off ? 'QRS' : f.pOn != null && i >= f.pOn && i <= f.pOff ? 'P' : i > f.off && i <= f.tEnd ? 'T' : null;
  function loopRange() { // largest |X|, |Y|, |Z| of the waves shown
    const fr = frame(); let m = 0.3; if (!fr) return 1;
    for (const X of shown()) for (let i = fr.a; i <= fr.b; i++) { const w = waveAt(fr.f, i); if (w && !S.show[w]) continue; m = Math.max(m, Math.abs(X.x[i]), Math.abs(X.y[i]), Math.abs(X.z[i])); }
    return m * 1.05;
  }

  function shown() { const o = []; if (S.frank && S.xyz) o.push(S.xyz); for (const j of S.pairs) if (S.vc[j]) o.push(S.vc[j]); return o.length ? o : (S.xyz ? [S.xyz] : []); }
  function drawPairs(ctx, xf, a, b, f) { // the selected Valdés curves: thin lines in their own colours
    ctx.lineJoin = 'round'; ctx.lineWidth = 1.4;
    for (const j of S.pairs) { const X = S.vc[j]; if (!X) continue; ctx.strokeStyle = PCOL[j % PCOL.length]; ctx.beginPath(); let on = false;
      for (let i = a; i <= b; i++) { const w = waveAt(f, i); if (!w || !S.show[w]) { on = false; continue; } const p = xf(X.x[i], X.y[i], X.z[i], i); if (on) ctx.lineTo(p[0], p[1]); else { ctx.moveTo(p[0], p[1]); on = true; } }
      ctx.stroke(); }
  }
  // ------------------------------------------------------------------ drawing helpers
  function drawLoop(ctx, xf, a, b, f) {
    const X = S.xyz, comets = S.show.com; ctx.lineJoin = 'round'; ctx.lineCap = 'round';
    for (const wv of ['P', 'T', 'QRS']) {
      if (!S.show[wv]) continue;
      const al = wv === 'QRS' ? 1 : 0.75;
      ctx.strokeStyle = TRACE; ctx.globalAlpha = al * (comets ? 0.3 : 1); ctx.lineWidth = wv === 'QRS' ? 2 : 1.6; ctx.beginPath(); let on = false;
      for (let i = a; i <= b; i++) { if (waveAt(f, i) !== wv) { on = false; continue; } const z = xf(X.x[i], X.y[i], X.z[i], i); if (on) ctx.lineTo(z[0], z[1]); else { ctx.moveTo(z[0], z[1]); on = true; } }
      ctx.stroke(); ctx.globalAlpha = al;
      if (comets) { // a teardrop every 2 ms: round head at the leading end, tapering tail behind it
        const step = Math.max(1, Math.round(0.002 * f.fs)); ctx.fillStyle = TRACE;
        for (let i = a + step; i <= b; i += step) { if (waveAt(f, i) !== wv) continue;
          const p0 = xf(X.x[i - step], X.y[i - step], X.z[i - step], i - step), p1 = xf(X.x[i], X.y[i], X.z[i], i);
          const dx = p1[0] - p0[0], dy = p1[1] - p0[1], L = Math.hypot(dx, dy); if (L < 0.3) { ctx.beginPath(); ctx.arc(p1[0], p1[1], 1.6, 0, 2 * Math.PI); ctx.fill(); continue; }
          const r = Math.min(2.4, 1.5 + L * 0.05), ux = dx / L, uy = dy / L, tl = Math.max(3, Math.min(L * 0.7, 7));
          ctx.beginPath(); ctx.moveTo(p1[0] - ux * tl, p1[1] - uy * tl); ctx.lineTo(p1[0] - uy * r, p1[1] + ux * r); ctx.arc(p1[0], p1[1], r, Math.atan2(ux, -uy), Math.atan2(-ux, uy)); ctx.closePath(); ctx.fill(); }
      }
    }
    ctx.globalAlpha = 1;
  }
  function arrow(ctx, p0, p1, col, w, head) {
    const dx = p1[0] - p0[0], dy = p1[1] - p0[1], L = Math.hypot(dx, dy); if (L < 1) return;
    const ux = dx / L, uy = dy / L, h = Math.min(head || 8, L * 0.5);
    ctx.strokeStyle = col; ctx.fillStyle = col; ctx.lineWidth = w; ctx.beginPath(); ctx.moveTo(p0[0], p0[1]); ctx.lineTo(p1[0] - ux * h * 0.6, p1[1] - uy * h * 0.6); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(p1[0], p1[1]); ctx.lineTo(p1[0] - ux * h - uy * h * 0.45, p1[1] - uy * h + ux * h * 0.45); ctx.lineTo(p1[0] - ux * h + uy * h * 0.45, p1[1] - uy * h - ux * h * 0.45); ctx.closePath(); ctx.fill();
  }

  // ------------------------------------------------------------------ the three planes, with a dim slice of the torso and heart
  function drawPlane(k) {
    const c = cells[k], ctx = c.bx, p = PL[k]; if (!c.W) return;
    ctx.fillStyle = '#171513'; ctx.fillRect(0, 0, c.W, c.H);
    const R0 = loopRange(), R = R0 * 0.62 / (MESH.r * 0.85), s = Math.max(20, Math.min(c.W - 24, c.H - 48)) * 0.5 / R * S.pz, cx = c.W / 2, cy = c.H / 2;
    const fwd = (x, y, z) => { const v = { x, y, z }; return [cx + s * p.r[1] * v[p.r[0]], cy + s * p.d[1] * v[p.d[0]]]; };
    c.fwd = fwd; c.cx = cx; c.cy = cy;
    const Rz = R / S.pz, st = Rz > 3 ? 1 : Rz > 1.5 ? 0.5 : Rz > 0.6 ? 0.25 : 0.1, Rv = Math.hypot(c.W, c.H) / 2 / s; ctx.lineWidth = 1;
    for (let r = st; r <= Math.min(Rv, R * 6) + 1e-9; r += st) { ctx.strokeStyle = Math.abs(r % 1) < 1e-9 ? '#33302b' : '#23211d'; ctx.beginPath(); ctx.arc(cx, cy, r * s, 0, 2 * Math.PI); ctx.stroke(); }
    ctx.strokeStyle = '#23211d'; ctx.beginPath(); for (let a = 0; a < 180; a += 30) { const dx = Math.cos(a * D2R) * Rv * s, dy = Math.sin(a * D2R) * Rv * s; ctx.moveTo(cx - dx, cy - dy); ctx.lineTo(cx + dx, cy + dy); } ctx.stroke();
    ctx.strokeStyle = '#544f47'; ctx.beginPath(); ctx.moveTo(0, cy); ctx.lineTo(c.W, cy); ctx.moveTo(cx, 0); ctx.lineTo(cx, c.H); ctx.stroke();
    const kL = MESH.r * 0.85 / R0, H0 = MESH.H0, cut = (seg, col) => { ctx.strokeStyle = col; ctx.lineWidth = 1.2; ctx.beginPath();
      for (let q = 0; q < seg.length; q += 6) { const p1 = fwd((seg[q] - H0[0]) / kL, (seg[q + 1] - H0[1]) / kL, (seg[q + 2] - H0[2]) / kL), p2 = fwd((seg[q + 3] - H0[0]) / kL, (seg[q + 4] - H0[1]) / kL, (seg[q + 5] - H0[2]) / kL); ctx.moveTo(p1[0], p1[1]); ctx.lineTo(p2[0], p2[1]); } ctx.stroke(); };
    if (S.show.thorax) cut(slice(MESH.torso, p.cut), 'rgba(210,198,178,.22)');
    if (S.show.heart) cut(slice(MESH.heart, p.cut), 'rgba(192,132,120,.42)');
    const e = Math.min(c.W, c.H) / 2 - 16; ctx.textBaseline = 'middle';
    const tag = (name, deg, x, y, align) => { ctx.font = '600 11px system-ui,sans-serif'; const w1 = ctx.measureText(name + ' ').width; ctx.font = '10.5px system-ui,sans-serif'; const w2 = ctx.measureText(deg).width;
      const x0 = align === 'left' ? x : align === 'right' ? x - w1 - w2 : x - (w1 + w2) / 2; ctx.textAlign = 'left';
      ctx.font = '600 11px system-ui,sans-serif'; ctx.fillStyle = '#f8ead3'; ctx.fillText(name, x0, y); ctx.font = '10.5px system-ui,sans-serif'; ctx.fillStyle = '#aca392'; ctx.fillText(deg, x0 + w1, y); };
    tag(p.lab.r, p.deg.r, cx + e - 2, cy - 9, 'right'); tag(p.lab.l, p.deg.l, cx - e + 2, cy - 9, 'left'); tag(p.lab.u, p.deg.u, cx, cy - e - 2, 'center'); tag(p.lab.d, p.deg.d, cx, cy + e + 4, 'center');
    ctx.font = '10.5px system-ui,sans-serif'; ctx.fillStyle = '#aca392'; ctx.textAlign = 'right'; ctx.fillText(`ring ${st} mV`, c.W - 6, c.H - 8);
    ctx.font = '600 12px system-ui,sans-serif'; ctx.fillStyle = PER; ctx.textAlign = 'left'; ctx.textBaseline = 'top'; ctx.fillText(p.title, 8, 7);
    const fr = frame(); if (fr) { drawPairs(ctx, (x, y, z) => fwd(x, y, z), fr.a, fr.b, fr.f); if (S.frank) drawLoop(ctx, (x, y, z) => fwd(x, y, z), fr.a, fr.b, fr.f); }
  }

  // ------------------------------------------------------------------ 3D: torso and heart, Frank's curve inside the heart, stretched along time base -> apex
  function viewMat() {
    const cy = Math.cos(S.v3.yaw * D2R), sy = Math.sin(S.v3.yaw * D2R), cp = Math.cos(S.v3.pitch * D2R), sp = Math.sin(S.v3.pitch * D2R);
    const V = [[cy, 0, sy], [sp * sy, cp, -sp * cy], [-cp * sy, sp, cp * cy]];
    const a = S.v3.spin * D2R, c = Math.cos(a), s = Math.sin(a), k = [HAX.x, HAX.y, HAX.z], K = [[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]];
    const Rs = [0, 1, 2].map(i => [0, 1, 2].map(j => (i === j ? c : 0) + (1 - c) * k[i] * k[j] + s * K[i][j]));
    return V.map(r => [0, 1, 2].map(j => r[0] * Rs[0][j] + r[1] * Rs[1][j] + r[2] * Rs[2][j]));
  }
  function draw3D() {
    const c = cells.D3, ctx = c.bx; if (!c.W) return;
    ctx.fillStyle = '#171513'; ctx.fillRect(0, 0, c.W, c.H);
    const M = viewMat(), H0 = MESH.H0, sc = Math.min(c.W, c.H) / 2.3 * S.v3.zoom, cx = c.W / 2, cy = c.H / 2;
    const Pw = (x, y, z) => { x -= H0[0]; y -= H0[1]; z -= H0[2]; return [cx + sc * (M[0][0] * x + M[0][1] * y + M[0][2] * z), cy + sc * (M[1][0] * x + M[1][1] * y + M[1][2] * z), M[2][0] * x + M[2][1] * y + M[2][2] * z]; };
    const zH = Pw(H0[0], H0[1], H0[2])[2], later = [];
    const mesh = (m, fill, edge, aFar, aNear) => { // faces far to near; the half nearer than the heart's centre is drawn over the curve
      const n = m.nv, X = new Float32Array(n), Y = new Float32Array(n), Z = new Float32Array(n);
      for (let i = 0; i < n; i++) { const p = Pw(m.P[3 * i], m.P[3 * i + 1], m.P[3 * i + 2]); X[i] = p[0]; Y[i] = p[1]; Z[i] = p[2]; }
      const nz = new Float32Array(m.nf), dz = new Float32Array(m.nf), ord = new Uint32Array(m.nf);
      for (let k = 0; k < m.nf; k++) { nz[k] = M[2][0] * m.N[3 * k] + M[2][1] * m.N[3 * k + 1] + M[2][2] * m.N[3 * k + 2]; dz[k] = (Z[m.I[3 * k]] + Z[m.I[3 * k + 1]] + Z[m.I[3 * k + 2]]) / 3; ord[k] = k; }
      ord.sort((p, q) => dz[p] - dz[q]);
      const faces = near => { for (const k of ord) { if ((dz[k] > zH) !== near) continue; const i0 = m.I[3 * k], i1 = m.I[3 * k + 1], i2 = m.I[3 * k + 2], sh = 0.35 + 0.65 * Math.abs(nz[k]);
          ctx.fillStyle = `rgba(${fill[0] * sh | 0},${fill[1] * sh | 0},${fill[2] * sh | 0},${near ? aNear : aFar})`; ctx.beginPath(); ctx.moveTo(X[i0], Y[i0]); ctx.lineTo(X[i1], Y[i1]); ctx.lineTo(X[i2], Y[i2]); ctx.fill(); } };
      const sil = near => { ctx.strokeStyle = edge; ctx.lineWidth = 1; ctx.beginPath();
        for (const e of m.E) { if (e.length < 4 || (nz[e[2]] > 0) === (nz[e[3]] > 0) || ((Z[e[0]] + Z[e[1]]) / 2 > zH) !== near) continue; ctx.moveTo(X[e[0]], Y[e[0]]); ctx.lineTo(X[e[1]], Y[e[1]]); } ctx.stroke(); };
      faces(false); sil(false); later.push(() => { faces(true); sil(true); });
    };
    if (S.show.thorax) mesh(MESH.torso, [147, 162, 155], 'rgba(210,198,178,.6)', 0.035, 0.03);
    if (S.show.heart) mesh(MESH.heart, [139, 99, 92], 'rgba(192,132,120,.55)', 0.16, 0.10);
    c.Pi = null;
    const fr = frame();
    if (fr) {
      const { f } = fr, st = S.show.stretch; let { a, b } = fr;
      if (st && S.win3 === 'qrs') { a = Math.max(0, f.on - Math.round(0.03 * f.fs)); b = Math.min(f.n - 1, f.off + Math.round(0.08 * f.fs)); }
      const kL = MESH.r * 0.85 / loopRange(), B0 = MESH.base, A0 = MESH.apex;
      const org = i => { if (!st) return H0; const t = 0.06 + 0.88 * (i - a) / Math.max(1, b - a); return [B0[0] + t * (A0[0] - B0[0]), B0[1] + t * (A0[1] - B0[1]), B0[2] + t * (A0[2] - B0[2])]; };
      const Pi = (x, y, z, i) => { const o = org(i); return Pw(o[0] + x * kL, o[1] + y * kL, o[2] + z * kL); };
      c.Pi = Pi; c.win = [a, b];
      if (st) { // time axis with ticks from QRS onset
        const msOf = i => (i - f.on) / f.fs * 1000, step = b - a > 0.5 * f.fs ? 100 : 40, tk = norm3(cross3(HAX, { x: 0, y: -1, z: 0 })), tl = 0.009 / kL, lo = 0.075 / kL;
        arrow(ctx, Pi(0, 0, 0, a), Pi(0, 0, 0, b), 'rgba(210,198,178,.7)', 1.2, 8);
        ctx.strokeStyle = 'rgba(210,198,178,.4)'; ctx.lineWidth = 1; ctx.beginPath();
        for (let t = Math.ceil(msOf(a) / step) * step; t <= msOf(b); t += step) { const i = f.on + t / 1000 * f.fs, p1 = Pi(tk.x * tl, tk.y * tl, tk.z * tl, i), p2 = Pi(-tk.x * tl, -tk.y * tl, -tk.z * tl, i); ctx.moveTo(p1[0], p1[1]); ctx.lineTo(p2[0], p2[1]); } ctx.stroke();
        ctx.font = '600 11px system-ui,sans-serif'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        const lab = (i, t, col) => { if (i == null || i < a || i > b) return; const p = Pi(tk.x * lo, tk.y * lo, tk.z * lo, i); ctx.fillStyle = col; ctx.fillText(t, p[0], p[1]); };
        lab(f.on, '0', PER); lab(f.off, 'J', PER); lab(f.pOn, 'P', '#c5baa7'); lab(f.tEnd, 'T', '#e8dbc5');
      }
      drawPairs(ctx, Pi, a, b, f); if (S.frank) drawLoop(ctx, Pi, a, b, f);
    }
    for (const g of later) g();
    if (S.show.elec && S.show.thorax) { ctx.font = '600 11px system-ui,sans-serif'; ctx.textAlign = 'left'; ctx.textBaseline = 'middle';
      for (const n in MESH.elec) { const e = MESH.elec[n], p = Pw(e[0], e[1], e[2]), far = p[2] < zH; ctx.fillStyle = far ? 'rgba(248,234,211,.4)' : '#f8ead3'; ctx.beginPath(); ctx.arc(p[0], p[1], far ? 2.5 : 3.2, 0, 2 * Math.PI); ctx.fill(); ctx.fillText(n, p[0] + 5, p[1] - 6); } }
    const ox = 34, oy = c.H - 34, tri = (v, t) => { const q = [M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2], M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2]]; arrow(ctx, [ox, oy], [ox + 20 * q[0], oy + 20 * q[1]], '#aca392', 1, 5); ctx.fillStyle = '#e8dbc5'; ctx.font = '10.5px system-ui,sans-serif'; ctx.textAlign = 'center'; ctx.fillText(t, ox + 28 * q[0], oy + 28 * q[1]); };
    tri([1, 0, 0], 'L'); tri([0, -1, 0], 'S'); tri([0, 0, 1], 'A');
  }
  const norm3 = v => { const l = Math.hypot(v.x, v.y, v.z) || 1; return { x: v.x / l, y: v.y / l, z: v.z / l }; };
  const cross3 = (a, b) => ({ x: a.y * b.z - a.z * b.y, y: a.z * b.x - a.x * b.z, z: a.x * b.y - a.y * b.x });

  // ------------------------------------------------------------------ scalar X, Y, Z and the 12 leads
  function drawXYZ() {
    const cv = $('#xyz'), ctx = cv.getContext('2d'), r = cv.getBoundingClientRect(), W = r.width, H = r.height; if (!W) return;
    ctx.fillStyle = '#171513'; ctx.fillRect(0, 0, W, H); S.xyzAx = null;
    const fr = frame(); if (!fr) return; const { f, a, b } = fr, x0 = 74, x1 = W - 10, X = i => x0 + (i - a) / (b - a) * (x1 - x0);
    S.xyzAx = { X, I: px => Math.round(a + (px - x0) / (x1 - x0) * (b - a)) };
    const rows = [['x', 'X', 'left +', 1], ['y', 'Y', 'inferior +', 1], ['z', 'Z', 'posterior +', -1]], rh = (H - 18) / 3;
    let am = 0.5; for (const k of ['x', 'y', 'z']) for (let i = a; i <= b; i++) am = Math.max(am, Math.abs(S.xyz[k][i]));
    const ys = rh * 0.44 / am, msOf = i => (i - f.on) / f.fs * 1000;
    ctx.lineWidth = 1;
    for (let t = Math.ceil(msOf(a) / 40) * 40; t <= msOf(b); t += 40) { const px = X(f.on + t / 1000 * f.fs); ctx.strokeStyle = t % 200 === 0 ? '#33302b' : '#1e1d1a'; ctx.beginPath(); ctx.moveTo(px, 0); ctx.lineTo(px, H - 16); ctx.stroke();
      if (t % 200 === 0) { ctx.fillStyle = '#aca392'; ctx.font = '10.5px system-ui,sans-serif'; ctx.textAlign = 'center'; ctx.fillText(t + ' ms', px, H - 5); } }
    const band = (i0, i1, lab, fill, col) => { if (i0 == null) return; ctx.fillStyle = fill; ctx.fillRect(X(i0), 0, X(i1) - X(i0), H - 16); ctx.fillStyle = col; ctx.font = '600 10.5px system-ui,sans-serif'; ctx.textAlign = 'center'; ctx.fillText(lab, (X(i0) + X(i1)) / 2, 9); };
    band(f.pOn, f.pOff, 'P', 'rgba(255,255,232,.045)', '#c5baa7'); band(f.on, f.off, 'QRS', 'rgba(210,198,178,.1)', PER); band(f.off, f.tEnd, 'T', 'rgba(255,255,232,.025)', '#e8dbc5');
    rows.forEach(([k, nm, sub, sg], ri) => { const mid = 14 + ri * rh + rh / 2;
      ctx.strokeStyle = '#423e38'; ctx.beginPath(); ctx.moveTo(x0, mid); ctx.lineTo(x1, mid); ctx.stroke();
      ctx.fillStyle = '#f8ead3'; ctx.font = '600 13px system-ui,sans-serif'; ctx.textAlign = 'left'; ctx.textBaseline = 'middle'; ctx.fillText(nm, 8, mid - 7);
      ctx.fillStyle = '#aca392'; ctx.font = '10.5px system-ui,sans-serif'; ctx.fillText(sub, 8, mid + 8);
      ctx.strokeStyle = TRACE; ctx.lineWidth = 1.6; ctx.beginPath(); for (let i = a; i <= b; i++) { const py = mid - sg * S.xyz[k][i] * ys; i === a ? ctx.moveTo(X(i), py) : ctx.lineTo(X(i), py); } ctx.stroke(); });
    ctx.fillStyle = '#aca392'; ctx.textAlign = 'left'; ctx.font = '10.5px system-ui,sans-serif'; ctx.fillText(`±${am.toFixed(2)} mV/row`, 8, 9);
  }
  function drawL12() {
    const cv = $('#l12'), ctx = cv.getContext('2d'), r = cv.getBoundingClientRect(), W = r.width, H = r.height; if (!W) return;
    ctx.fillStyle = '#171513'; ctx.fillRect(0, 0, W, H); S.l12Ax = null;
    const fr = frame(); if (!fr) return; const { f, a, b } = fr, L = S.src.L, cols = 4, cw = W / cols, rh = H / 3; // standard 3×4: I aVR V1 V4 / II aVL V2 V5 / III aVF V3 V6
    let am = 0.5; for (const k of LEADS) for (let i = a; i <= b; i++) am = Math.max(am, Math.abs(L[k][i]));
    const ys = rh * 0.42 / am; S.l12Ax = { cols, cw, a, b };
    LEADS.forEach((k, idx) => {
      const ci = Math.floor(idx / 3), ri = idx % 3, x0 = ci * cw + 4, x1 = (ci + 1) * cw - 4, y0 = ri * rh, mid = y0 + rh * 0.56, X = i => x0 + (i - a) / (b - a) * (x1 - x0);
      ctx.strokeStyle = '#312e29'; ctx.lineWidth = 1; ctx.strokeRect(ci * cw + 0.5, y0 + 0.5, cw - 1, rh - 1);
      ctx.strokeStyle = '#23211d'; ctx.beginPath(); for (let t = Math.ceil((a - f.on) / f.fs * 5) / 5; t <= (b - f.on) / f.fs; t += 0.2) { const px = X(f.on + t * f.fs); ctx.moveTo(px, y0 + 4); ctx.lineTo(px, y0 + rh - 4); } ctx.moveTo(x0, mid); ctx.lineTo(x1, mid); ctx.stroke();
      ctx.strokeStyle = TRACE; ctx.lineWidth = 1.5; ctx.beginPath(); for (let i = a; i <= b; i++) { const py = mid - L[k][i] * ys; i === a ? ctx.moveTo(X(i), py) : ctx.lineTo(X(i), py); } ctx.stroke();
      ctx.fillStyle = '#f8ead3'; ctx.font = '600 12px system-ui,sans-serif'; ctx.textAlign = 'left'; ctx.textBaseline = 'top'; ctx.fillText(k, x0 + 3, y0 + 5); });
    ctx.textBaseline = 'alphabetic';
  }

  // ------------------------------------------------------------------ cursor (overlay canvases; cheap enough to redraw every frame while playing)
  function drawCursor() {
    for (const k in cells) cells[k].tx.clearRect(0, 0, cells[k].W, cells[k].H);
    for (const id of ['xyz', 'l12']) { const t = $('#' + id + '-top'), r = t.getBoundingClientRect(); t.getContext('2d').clearRect(0, 0, r.width, r.height); }
    const fr = frame(), cv = $('#cur-v'); if (!fr) { cv.textContent = ''; return; } const showArrow = S.frank;
    const { f, a, b } = fr, i = Math.max(a, Math.min(b, S.cur | 0)), v = { x: S.xyz.x[i], y: S.xyz.y[i], z: S.xyz.z[i] };
    for (const k of ['F', 'H', 'S']) { const c = cells[k]; if (!c.fwd || !showArrow) continue; const p = c.fwd(v.x, v.y, v.z); arrow(c.tx, [c.cx, c.cy], p, SEL, 1.6, 8); c.tx.beginPath(); c.tx.arc(p[0], p[1], 3.5, 0, 2 * Math.PI); c.tx.fillStyle = SEL; c.tx.fill(); }
    const c3 = cells.D3;
    if (c3.Pi && i >= c3.win[0] && i <= c3.win[1]) {
      // fading volumetric cloud over the last 80 ms: every curve on screen sweeps a sheet out from the time axis, and at each
      // time step the curves' points, ordered around the heart's axis, close into a cross-section; additive, so it is densest where the curves agree
      const list = []; if (S.frank) list.push(S.xyz); for (const j of S.pairs) if (S.vc[j]) list.push(S.vc[j]);
      if (list.length) { const ctx = c3.tx, n = Math.round(0.08 * f.fs), st = Math.max(1, Math.round(f.fs / 500)), j0 = Math.max(c3.win[0], i - n);
        const e1 = norm3(cross3(HAX, { x: 0, y: -1, z: 0 })), e2 = cross3(HAX, e1), m = list.length, k0 = 0.16 / Math.sqrt(m);
        const slice = j => { const pts = list.map(X => { const x = X.x[j], y = X.y[j], z = X.z[j]; return { a: Math.atan2(x * e2.x + y * e2.y + z * e2.z, x * e1.x + y * e1.y + z * e1.z), p: c3.Pi(x, y, z, j), X }; });
          pts.sort((u, v) => u.a - v.a); return { o: c3.Pi(0, 0, 0, j), pts }; };
        const tri = (p, q, r) => { ctx.beginPath(); ctx.moveTo(p[0], p[1]); ctx.lineTo(q[0], q[1]); ctx.lineTo(r[0], r[1]); ctx.closePath(); ctx.fill(); };
        ctx.save(); ctx.globalCompositeOperation = 'lighter';
        let prev = slice(j0);
        for (let j = j0 + st; j <= i; j += st) { const cur = slice(j), fade = 1 - (i - j) / n;
          ctx.fillStyle = `rgba(248,234,211,${(k0 * fade).toFixed(3)})`;
          for (const q of cur.pts) { const p0 = prev.pts.find(u => u.X === q.X).p; tri(prev.o, p0, q.p); tri(prev.o, q.p, cur.o); } // each curve's sheet
          if (m > 1) for (let k = 0; k < m; k++) { if (m === 2 && k === 1) break; tri(cur.o, cur.pts[k].p, cur.pts[(k + 1) % m].p); } // cross-section
          prev = cur; }
        ctx.restore(); }
      if (showArrow) arrow(c3.tx, c3.Pi(0, 0, 0, i), c3.Pi(v.x, v.y, v.z, i), SEL, 1.6, 8);
    }
    for (const id of ['xyz', 'l12']) { const ctx = $('#' + id + '-top').getContext('2d'), H = $('#' + id + '-top').getBoundingClientRect().height; ctx.strokeStyle = 'rgba(248,234,211,.8)'; ctx.lineWidth = 1; ctx.beginPath();
      if (id === 'xyz' && S.xyzAx) { const px = S.xyzAx.X(i); ctx.moveTo(px, 0); ctx.lineTo(px, H - 16); }
      if (id === 'l12' && S.l12Ax) { const A = S.l12Ax; for (let ci = 0; ci < A.cols; ci++) { const x0 = ci * A.cw + 4, x1 = (ci + 1) * A.cw - 4, px = x0 + (i - A.a) / (A.b - A.a) * (x1 - x0); ctx.moveTo(px, 0); ctx.lineTo(px, H); } }
      ctx.stroke(); }
    const ms = Math.round((i - f.on) / f.fs * 1000), w = waveAt(f, i), txt = `${ms >= 0 ? '+' : ''}${ms} ms${w ? ' · ' + w : ''} · ${Math.hypot(v.x, v.y, v.z).toFixed(2)} mV`;
    if (cv.textContent !== txt) cv.textContent = txt;
    const cur = $('#cur'); cur.min = a; cur.max = b; if (+cur.value !== i) cur.value = i;
  }
  let pend = false;
  function redraw() { if (pend) return; pend = true; requestAnimationFrame(() => { pend = false; drawPlane('F'); drawPlane('H'); drawPlane('S'); draw3D(); drawXYZ(); drawL12(); drawCursor(); }); }

  // ------------------------------------------------------------------ the loaded EKG
  function setStatus(t, err) { const s = $('#status'); s.innerHTML = t; s.classList.toggle('err', !!err); }
  function setSource(src) {
    S.src = src; S.xyz = null;
    S.vc = {};
    if (src) { S.xyz = VM.toXYZ(src.L); VM.debase(S.xyz, src.f); S.cur = src.f.on + Math.round(0.04 * src.fs);
      const f = src.f, a0 = f.pOff != null ? f.pOff + 1 : Math.max(0, f.on - Math.round(0.03 * f.fs)), b0 = Math.max(a0 + 1, f.on - 1);
      const base = k => { const v = src.L[k]; let m = 0; for (let i = a0; i < b0; i++) m += v[i]; return m / (b0 - a0); };
      PAIRS.forEach(([A, B], j) => { const la = src.L[A], lb = src.L[B], ba = base(A), bb = base(B), ua = U[A], ub = U[B], n = la.length, x = new Float64Array(n), y = new Float64Array(n), z = new Float64Array(n);
        for (let i = 0; i < n; i++) { const p = la[i] - ba, q = lb[i] - bb; x[i] = p * ua.x + q * ub.x; y[i] = p * ua.y + q * ub.y; z[i] = p * ua.z + q * ub.z; }
        S.vc[j] = { x, y, z }; }); }
    stop(); redraw();
  }
  function fromMeasure(m, interp) {
    const L = {}; for (const k of LEADS) if (m.med[k]) L[k] = Float64Array.from(m.med[k].sig);
    const miss = VM.completeLimb(L); if (miss.length) { setStatus(`Missing ${miss.join(', ')}.`, true); return null; }
    const n = L.I.length, f = VM.fiducials(m, n), rh = interp && interp.scenario && interp.scenario.rhythm;
    if (['af', 'afl', 'vt'].includes(rh) || !(m.pr > 0)) { f.pOn = null; f.pOff = null; }
    return { L, fs: m.fs, n, f };
  }
  function shareMedians(m, label) { // the median beats, for the Valdés page
    try { const r4 = a => Array.from(a, v => Math.round(v * 1e4) / 1e4), L = {}; for (const k of LEADS) if (m.med[k]) L[k] = r4(m.med[k].sig);
      sessionStorage.setItem('conductionsim-ekg', JSON.stringify({ kind: 'measured', label, fs: m.fs, on: m.on, off: m.off, hr: m.hr, qrs: m.qrs, nBeats: m.nBeats, pr: m.pr, qtc: m.qtc, L, t: Date.now() })); } catch (e) { /* storage unavailable */ }
  }
  function fromMedians() { // a simulator demonstration: only its median beats are shared
    let o = null; try { o = JSON.parse(sessionStorage.getItem('conductionsim-ekg') || 'null'); } catch (e) { o = null; }
    if (!o || !o.L || !(o.fs > 0)) return null;
    const L = {}; for (const k of LEADS) { const a = o.L[k]; if (Array.isArray(a) && a.length > 10) L[k] = Float64Array.from(a, v => +v || 0); }
    if (VM.completeLimb(L).length) return null;
    const n = L.I.length, hr = +o.hr || 70, m = { fs: +o.fs, on: Math.round(+o.on || 0), off: Math.round(+o.off || 1), pr: o.pr > 0 ? +o.pr : null, qt: o.qtc > 0 ? o.qtc * Math.sqrt(60 / hr) : null, hr, rrMed: 60000 / hr, pPresent: o.pr > 0 };
    const f = VM.fiducials(m, n); if (!(m.pr > 0)) { f.pOn = null; f.pOff = null; }
    return { L, fs: m.fs, n, f };
  }
  async function restore() { // load whatever EKG the other pages have open
    const s = SH.read(); S.srcT = s ? s.t : 0;
    if (s && s.kind === 'sample') { $('#sel-sample').value = s.name; await loadSample(s.name, s.label, true); return; }
    if (s && s.kind === 'upload' && s.img) { $('#sel-sample').value = ''; try { S.img = await SH.toCanvas(s.img); S.sampleName = null; S.rowOverride = null; await analyse(s.name || 'Uploaded EKG'); } catch (e) { setStatus('Could not reopen the uploaded EKG.', true); } return; }
    $('#sel-sample').value = ''; S.img = null; S.dig = null; drawOverlay(); setSource(fromMedians());
  }

  // ------------------------------------------------------------------ upload and reading (the simulator's reader)
  function consentOK() { try { return localStorage.getItem('conductionsim-consent') === '1'; } catch (e) { return !!S.consent; } }
  function askConsent() { return new Promise(res => { const d = $('#consent'); d.hidden = false; $('#consent-ok').focus();
    const done = ok => { d.hidden = true; if (ok) { S.consent = true; try { localStorage.setItem('conductionsim-consent', '1'); } catch (e) {} } res(ok); };
    $('#consent-ok').onclick = () => done(true); $('#consent-no').onclick = () => done(false); }); }
  async function handleFile(file) {
    if (!consentOK() && !(await askConsent())) return;
    S.sampleName = null; S.rowOverride = null; traceNetReady(); setStatus('Reading ' + esc(file.name) + ' …');
    let c; try { c = /pdf$/i.test(file.type) || /\.pdf$/i.test(file.name) ? await renderPdf(file) : await renderImage(file); }
    catch (err) { setStatus('Could not open the file: ' + esc(err.message), true); return; }
    S.img = c; $('#sel-sample').value = '';
    S.srcT = SH.save({ kind: 'upload', name: file.name, img: SH.toJPEG(c) });
    analyse(file.name);
  }
  async function loadSample(name, label, restoring) {
    setStatus('Loading…');
    try { const r = await fetch('samples/' + name + '.png'), bmp = await createImageBitmap(await r.blob());
      const c = document.createElement('canvas'); c.width = bmp.width; c.height = bmp.height; c.getContext('2d').drawImage(bmp, 0, 0);
      S.rowOverride = null; S.img = c; S.sampleName = label;
      if (!restoring) S.srcT = SH.save({ kind: 'sample', name, label });
      await analyse('Sample: ' + label); }
    catch (e) { setStatus('Could not load the sample: ' + esc(e.message), true); }
  }
  async function renderImage(file) {
    const url = URL.createObjectURL(file), img = new Image(); img.src = url; await img.decode();
    const sc = Math.min(1, 2400 / img.naturalWidth), c = document.createElement('canvas'); c.width = Math.round(img.naturalWidth * sc); c.height = Math.round(img.naturalHeight * sc);
    const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height); x.drawImage(img, 0, 0, c.width, c.height); URL.revokeObjectURL(url); return c;
  }
  let pdfjs = null;
  async function renderPdf(file) {
    const base = new URL('vendor/pdfjs/', document.baseURI).href;
    if (!pdfjs) { pdfjs = await import(base + 'pdf.min.js'); pdfjs.GlobalWorkerOptions.workerSrc = base + 'pdf.worker.min.js'; }
    const doc = await pdfjs.getDocument({ data: new Uint8Array(await file.arrayBuffer()), isEvalSupported: false, standardFontDataUrl: base + 'standard_fonts/', wasmUrl: base + 'wasm/' }).promise;
    const page = await doc.getPage(1), v0 = page.getViewport({ scale: 1 }), vp = page.getViewport({ scale: Math.min(4, 2200 / Math.max(v0.width, v0.height)) });
    const c = document.createElement('canvas'); c.width = Math.round(vp.width); c.height = Math.round(vp.height);
    const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height); await page.render({ canvasContext: x, viewport: vp }).promise;
    if (c.height > c.width * 1.15) { const r = document.createElement('canvas'); r.width = c.height; r.height = c.width; const rx = r.getContext('2d'); rx.translate(r.width, 0); rx.rotate(Math.PI / 2); rx.drawImage(c, 0, 0); return r; }
    return c;
  }
  let tnPromise = null; const tnCache = new Map();
  function traceNetReady() {
    if (typeof TraceNet === 'undefined') return Promise.resolve(false);
    if (!tnPromise) tnPromise = TraceNet.load(new URL('model/', document.baseURI).href).then(() => true).catch(() => false);
    return tnPromise;
  }
  function netMaskCached(img, pxPerMm) {
    const d = img.data; let h = 0; for (let i = 0; i < d.length; i += 4093) h = (h * 31 + d[i]) | 0;
    const key = img.width + 'x' + img.height + '@' + pxPerMm.toFixed(2) + '#' + h;
    if (!tnCache.has(key)) { if (tnCache.size > 4) tnCache.clear(); tnCache.set(key, TraceNet.maskFor(img, pxPerMm)); }
    return tnCache.get(key);
  }
  async function analyse(label) {
    const c = S.img; if (!c) return;
    setStatus('Reading the traces…'); await new Promise(r => setTimeout(r, 20));
    const im = c.getContext('2d').getImageData(0, 0, c.width, c.height), o = {};
    const lay = $('#sel-layout').value; if (lay !== 'auto') o.layout = lay;
    o.speed = parseFloat($('#sel-speed').value) || 25; if (S.rowOverride) o.rows = S.rowOverride;
    let D, m;
    try { D = DG.digitize(im, o); m = DG.measure(D); } catch (err) { setStatus('Could not read the traces: ' + esc(err.message), true); return; }
    if (!S.sampleName && await traceNetReady()) {
      try { const D2 = DG.digitize(im, Object.assign({}, o, { traceMask: netMaskCached })); if (D2.traceSource === 'net') { const m2 = DG.measure(D2); if (m2.ok && (!m.ok || Math.abs(m2.nBeats - m.nBeats) > 1)) { D = D2; m = m2; } } } catch (e) { /* keep the first reading */ } }
    S.dig = D; drawOverlay();
    if (!m.ok) { setStatus('Could not find usable lead traces. Open "Source EKG", adjust the layout or drag the row lines, then Re-analyse.', true); $('#src').open = true; return; }
    const src = fromMeasure(m, IP.interpret(m)); if (!src) return;
    shareMedians(m, label || 'Uploaded EKG'); setSource(src); setStatus('');
  }
  function drawOverlay() {
    const cnv = $('#ecg-img'), c = S.img, wrap = $('#ecg-wrap');
    if (!c) { wrap.classList.add('empty'); return; } wrap.classList.remove('empty');
    const W = wrap.clientWidth || 600, sc = W / c.width; cnv.width = Math.round(W * 2); cnv.height = Math.round(c.height * sc * 2); cnv.style.height = (c.height * sc) + 'px';
    const x = cnv.getContext('2d'); x.setTransform(2 * sc, 0, 0, 2 * sc, 0, 0); x.drawImage(c, 0, 0);
    const D = S.dig; if (!D) return; const lw = 1 / sc;
    if ($('#chk-trace').checked && D.debug) {
      const cols = ['#e3342f', '#9b51e0', '#f2994a', '#2d9cdb', '#27ae60', '#eb5757'];
      for (const t of D.debug.traces || []) { x.strokeStyle = cols[t.r % cols.length]; x.globalAlpha = 0.75; x.lineWidth = 1.4 * lw; x.beginPath(); t.y.forEach((y, i) => i ? x.lineTo(t.x0 + i, y) : x.moveTo(t.x0, y)); x.stroke(); }
      x.globalAlpha = 1; x.font = `${12 * lw}px system-ui`; x.fillStyle = '#0a7d3b';
      for (const col of D.debug.cols || []) { x.strokeStyle = 'rgba(10,125,59,.5)'; x.lineWidth = lw; x.strokeRect(col[0], col[2], col[1] - col[0], col[3] - col[2]); x.fillText(col[4].replace('*', ' (rhythm)'), col[0] + 3 * lw, col[2] + 13 * lw); }
    }
    x.strokeStyle = 'rgba(40,110,255,.85)'; x.lineWidth = 1.5 * lw; x.setLineDash([6 * lw, 4 * lw]);
    for (const y of D.rows || []) { x.beginPath(); x.moveTo(0, y); x.lineTo(c.width, y); x.stroke(); } x.setLineDash([]);
  }
  { // drag a row line on the source image onto its trace
    const cnv = $('#ecg-img'); let drag = -1;
    const toImg = e => (e.clientY - cnv.getBoundingClientRect().top) * S.img.width / cnv.getBoundingClientRect().width;
    cnv.addEventListener('pointerdown', e => { if (!S.dig || !S.img) return; const y = toImg(e), rows = S.dig.rows || [], tol = 12 * S.img.width / cnv.getBoundingClientRect().width;
      let bi = -1, bd = tol; rows.forEach((ry, i) => { const d = Math.abs(ry - y); if (d < bd) { bd = d; bi = i; } });
      if (bi >= 0) { drag = bi; S.rowOverride = rows.slice(); cnv.setPointerCapture(e.pointerId); e.preventDefault(); } });
    cnv.addEventListener('pointermove', e => { if (drag < 0) return; const y = toImg(e); S.rowOverride[drag] = y; S.dig.rows[drag] = y; drawOverlay(); });
    const up = () => { drag = -1; }; cnv.addEventListener('pointerup', up); cnv.addEventListener('pointercancel', up);
  }

  // ------------------------------------------------------------------ controls
  // pinch to zoom: trackpads send ctrl+wheel (Chrome, Firefox, Edge) or gesture events (Safari); touch screens send two pointers
  function pinch(el, get, set) {
    el.addEventListener('wheel', e => { if (!e.ctrlKey) return; e.preventDefault(); set(get() * Math.exp(-e.deltaY * 0.01)); }, { passive: false });
    const pts = new Map(); let g0 = 1; el.addEventListener('gesturestart', e => { e.preventDefault(); g0 = get(); });
    el.addEventListener('gesturechange', e => { e.preventDefault(); if (!pts.size) set(g0 * e.scale); }); // touch screens use the pointers below
    el.addEventListener('gestureend', e => e.preventDefault());
    let d0 = 0, z0 = 1; const dist = () => { const [a, b] = [...pts.values()]; return Math.hypot(a.x - b.x, a.y - b.y); };
    el.addEventListener('pointerdown', e => { if (e.pointerType !== 'touch') return; pts.set(e.pointerId, { x: e.clientX, y: e.clientY }); if (pts.size === 2) { d0 = dist(); z0 = get(); } });
    el.addEventListener('pointermove', e => { if (!pts.has(e.pointerId)) return; pts.set(e.pointerId, { x: e.clientX, y: e.clientY }); if (pts.size === 2 && d0 > 0) set(z0 * dist() / d0); });
    const end = e => { pts.delete(e.pointerId); d0 = 0; }; el.addEventListener('pointerup', end); el.addEventListener('pointercancel', end);
    el.pinching = () => pts.size > 1;
  }
  const setPZ = z => { S.pz = Math.max(0.5, Math.min(8, z)); redraw(); };
  document.querySelectorAll('#planes .zb button').forEach(b => b.onclick = () => setPZ(S.pz * (b.dataset.z > 0 ? 1.25 : 0.8)));
  for (const k of ['F', 'H', 'S']) { const el = cells[k].t;
    pinch(el, () => S.pz, setPZ);
    el.addEventListener('dblclick', () => setPZ(1.5625)); }
  { // 3D: drag to turn, shift-drag to spin about t (the heart's axis), ctrl/pinch-wheel to zoom
    const el = cells.D3.t, wrapA = x => ((x + 540) % 360) - 180; let d = null;
    const thI = $('#th'), thV = $('#thv'), syncTh = () => { thI.value = Math.round(S.v3.spin); thV.textContent = Math.round(S.v3.spin) + '°'; };
    const r3 = () => { draw3D(); drawCursor(); };
    thI.addEventListener('input', () => { S.v3.spin = +thI.value; syncTh(); r3(); });
    el.addEventListener('pointerdown', e => { d = { x: e.clientX, y: e.clientY }; el.setPointerCapture(e.pointerId); });
    el.addEventListener('pointermove', e => { if (!d || el.pinching()) { if (d) d = { x: e.clientX, y: e.clientY }; return; } const dx = e.clientX - d.x, dy = e.clientY - d.y; d = { x: e.clientX, y: e.clientY };
      if (e.shiftKey) { S.v3.spin = wrapA(S.v3.spin + dx * 0.6); syncTh(); } else { S.v3.yaw = wrapA(S.v3.yaw + dx * 0.5); S.v3.pitch = Math.max(-89, Math.min(89, S.v3.pitch + dy * 0.5)); } r3(); });
    const up = () => { d = null; }; el.addEventListener('pointerup', up); el.addEventListener('pointercancel', up);
    pinch(el, () => S.v3.zoom, z => { S.v3.zoom = Math.max(0.4, Math.min(6, z)); r3(); });
    el.addEventListener('keydown', e => { const k = e.key, st = e.shiftKey ? 10 : 3; let h = true;
      if (k === 'ArrowLeft') S.v3.yaw = wrapA(S.v3.yaw - st); else if (k === 'ArrowRight') S.v3.yaw = wrapA(S.v3.yaw + st); else if (k === 'ArrowUp') S.v3.pitch = Math.max(-89, S.v3.pitch - st); else if (k === 'ArrowDown') S.v3.pitch = Math.min(89, S.v3.pitch + st);
      else if (k === ',') { S.v3.spin = wrapA(S.v3.spin - st); syncTh(); } else if (k === '.') { S.v3.spin = wrapA(S.v3.spin + st); syncTh(); } else h = false; if (h) { e.preventDefault(); r3(); } });
    const view = (yaw, pitch) => { S.v3.yaw = yaw; S.v3.pitch = pitch; S.v3.spin = 0; syncTh(); r3(); };
    $('#vF').onclick = () => view(0, 0); $('#vL').onclick = () => view(-90, 0); $('#vT').onclick = () => view(0, -89); $('#vO').onclick = () => view(36, 10);
    $('#vA').onclick = () => { const y = Math.atan2(-HAX.x, HAX.z) / D2R, z1 = -Math.sin(y * D2R) * HAX.x + Math.cos(y * D2R) * HAX.z; view(y, Math.max(-89, Math.min(89, Math.atan2(-HAX.y, z1) / D2R))); };
    $('#zi').onclick = () => { S.v3.zoom = Math.min(5, S.v3.zoom * 1.2); r3(); }; $('#zo').onclick = () => { S.v3.zoom = Math.max(0.4, S.v3.zoom / 1.2); r3(); };
    syncTh();
  }
  for (const id of ['xyz', 'l12']) { const el = $('#' + id + '-top'); let on = false;
    const go = e => { const fr = frame(); if (!fr) return; const X = e.clientX - el.getBoundingClientRect().left; let i = null;
      if (id === 'xyz' && S.xyzAx) i = S.xyzAx.I(X); else if (S.l12Ax) { const A = S.l12Ax, ci = Math.max(0, Math.min(A.cols - 1, Math.floor(X / A.cw))), x0 = ci * A.cw + 4, x1 = (ci + 1) * A.cw - 4; i = Math.round(A.a + (X - x0) / (x1 - x0) * (A.b - A.a)); }
      if (i != null) { S.cur = Math.max(fr.a, Math.min(fr.b, i)); drawCursor(); } };
    el.addEventListener('pointerdown', e => { on = true; el.setPointerCapture(e.pointerId); stop(); go(e); }); el.addEventListener('pointermove', e => { if (on) go(e); });
    el.addEventListener('pointerup', () => { on = false; }); el.addEventListener('pointercancel', () => { on = false; }); }
  $('#cur').addEventListener('input', e => { S.cur = +e.target.value; stop(); drawCursor(); });
  let lastT = 0;
  function tick(t) { if (!S.playing) return; const fr = frame(); if (!fr) { stop(); return; } const dt = Math.min(0.05, (t - (lastT || t)) / 1000); lastT = t;
    S.cur += dt * fr.f.fs * (+$('#sel-speed-play').value || 0.1); if (S.cur > fr.b) S.cur = fr.a; drawCursor(); requestAnimationFrame(tick); }
  function stop() { S.playing = false; $('#btn-play').textContent = '▶'; $('#btn-play').setAttribute('aria-label', 'Play'); }
  $('#btn-play').onclick = () => { if (S.playing) { stop(); return; } if (!frame()) return; S.playing = true; lastT = 0; $('#btn-play').textContent = '❚❚'; $('#btn-play').setAttribute('aria-label', 'Pause'); requestAnimationFrame(tick); };

  $('#file').addEventListener('change', e => { const f = e.target.files[0]; if (f) handleFile(f); e.target.value = ''; });
  $('#sel-sample').onchange = e => { const v = e.target.value; if (v) loadSample(v, e.target.selectedOptions[0].textContent); };
  { // curve buttons: Frank, the 16 Valdés pairs, and two group buttons (aVF⟂V2 belongs to both groups; I⟂aVF sits with the aVF group, V2⟂V6 with the V2 group)
    const GROUPS = { avf: { label: 'aVF group', js: [0, 5, 6, 7, 8, 9, 10] }, v2: { label: 'V2 group', js: [4, 6, 11, 12, 13, 14, 15] } };
    const box = $('#curves'), pb = j => `<button class="cchip" data-j="${j}" style="--c:${PCOL[j % PCOL.length]}">${PAIRS[j][0]}⟂${PAIRS[j][1]}</button>`;
    box.innerHTML = `<button class="cchip on" data-j="f" style="--c:#ddd78d" aria-pressed="true">Frank</button>` + [1, 2, 3].map(pb).join('')
      + `<button class="cchip grp" data-g="avf">aVF group</button>` + GROUPS.avf.js.map(pb).join('')
      + `<button class="cchip grp" data-g="v2">V2 group</button>` + [4, 11, 12, 13, 14, 15].map(pb).join('');
    const sync = () => { box.querySelectorAll('.cchip').forEach(b => { const j = b.dataset.j, g = b.dataset.g;
      const on = g ? GROUPS[g].js.every(n => S.pairs.has(n)) : j === 'f' ? S.frank : S.pairs.has(+j); b.classList.toggle('on', on); b.setAttribute('aria-pressed', on); }); redraw(); };
    box.querySelectorAll('.cchip').forEach(b => b.onclick = () => { const j = b.dataset.j, g = b.dataset.g;
      if (g) { const js = GROUPS[g].js, all = js.every(n => S.pairs.has(n)); js.forEach(n => all ? S.pairs.delete(n) : S.pairs.add(n)); }
      else if (j === 'f') S.frank = !S.frank; else { const n = +j; if (S.pairs.has(n)) S.pairs.delete(n); else S.pairs.add(n); }
      sync(); });
  }
  $('#sel-win3').onchange = e => { S.win3 = e.target.value; redraw(); };
  for (const k of ['com', 'elec']) $('#s-' + k).onchange = e => { S.show[k] = e.target.checked; redraw(); };
  for (const id of ['#sel-layout', '#sel-speed']) $(id).onchange = () => { S.rowOverride = null; if (S.img) analyse(); };
  $('#btn-reanalyse').onclick = () => { if (S.img) analyse(); };
  $('#chk-trace').onchange = drawOverlay;
  $('#src').addEventListener('toggle', drawOverlay);
  let dragDepth = 0;
  document.addEventListener('dragenter', e => { e.preventDefault(); dragDepth++; $('#drop').classList.add('on'); });
  document.addEventListener('dragleave', () => { if (--dragDepth <= 0) { dragDepth = 0; $('#drop').classList.remove('on'); } });
  document.addEventListener('dragover', e => e.preventDefault());
  document.addEventListener('drop', e => { e.preventDefault(); dragDepth = 0; $('#drop').classList.remove('on'); const f = e.dataTransfer.files[0]; if (f) handleFile(f); });
  addEventListener('resize', () => { if ($('#src').open) drawOverlay(); });

  // start with the EKG the other pages have open; coming back to this page (back/forward cache) re-checks it
  restore();
  addEventListener('pageshow', e => { if (!e.persisted) return; const s = SH.read(); if ((s ? s.t : 0) !== S.srcT) restore(); });
})();
