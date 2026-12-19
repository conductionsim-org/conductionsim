// CS lead page model: coronary-sinus lead placement and CRT pacing on the simulator's heart (engine.js).
// LV wall coordinates: theta (deg) around the long axis (lateral ~ +20, anterior ~ +110, inferior ~ -115, septum ~ ±175)
// and zn (0 apex -> 100 base, from the asset). Veins run on the LV epicardium in these coordinates.
(function (root) {
  'use strict';
  const D2R = Math.PI / 180;
  // Abbott Quartet family: D1 tip; D1-M3 and D1-P4 from the Gallant programming guide (Step 4, MultiPoint pacing);
  // M2 is placed 20 mm from D1 on every model (not given there)
  const MODELS = {
    '1458Q': { name: 'Quartet 1458Q', M2: 20, M3: 30, P4: 47 },
    '1457Q': { name: 'Quartet 1457Q', M2: 20, M3: 30, P4: 47 },
    '1456Q': { name: 'Quartet 1456Q', M2: 20, M3: 30, P4: 40 },
    '1458QL': { name: 'Quartet 1458QL', M2: 20, M3: 47, P4: 60 }
  };
  const VECS = ['D1-M2', 'D1-P4', 'D1-RV coil', 'M2-P4', 'M2-RV coil', 'M3-M2', 'M3-P4', 'M3-RV coil', 'P4-M2', 'P4-RV coil'];
  const ELS = ['D1', 'M2', 'M3', 'P4'];
  // venous tributaries: theta at the AV groove, drift (deg per zn unit toward the apex), deepest zn
  const BRANCHES = {
    ant: { name: 'Anterior interventricular', th0: 126, drift: 0.05, zmin: 8 },
    al: { name: 'Anterolateral', th0: 78, drift: 0.12, zmin: 22 },
    lat: { name: 'Lateral (marginal)', th0: 25, drift: 0.12, zmin: 18 },
    pl: { name: 'Posterolateral', th0: -30, drift: 0.12, zmin: 20 },
    post: { name: 'Posterior', th0: -82, drift: 0.08, zmin: 22 },
    mcv: { name: 'Middle cardiac', th0: -140, drift: -0.02, zmin: 8 }
  };
  const OSTIUM = -150, GROOVE = 94;
  const WALLS = [['Anterior', 'Ant', 110], ['Anterolateral', 'AL', 65], ['Lateral', 'Lat', 20], ['Posterolateral', 'PL', -25], ['Posterior', 'Post', -95]];
  const wallOf = th => th > 90 ? 0 : th > 42 ? 1 : th > -2 ? 2 : th > -60 ? 3 : 4;
  const levelOf = zn => zn > 66 ? 'Basal' : zn > 33 ? 'Mid' : 'Apical';
  const segName = (th, zn) => levelOf(zn) === 'Apical' ? 'Apical' : levelOf(zn) + ' ' + WALLS[wallOf(th)][0].toLowerCase();

  function create(HE, H) {
    const A = H.A, N = H.N, K = HE.K, pos = H.pos;
    const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], nz = v => { const l = Math.hypot(v[0], v[1], v[2]); return v.map(x => x / l); };
    const la = A.la, ap = A.apex.map(v => v * K);
    const s1 = nz(A.Sdir.map((x, i) => x - dot(A.Sdir, la) * la[i])), a1 = nz(A.Adir.map((x, i) => x - dot(A.Adir, la) * la[i] - dot(A.Adir, s1) * s1[i]));
    const TH = new Float32Array(N), isVent = i => A.typ[i] >= 1 && A.typ[i] <= 3, isLV = i => A.typ[i] === 1 || A.typ[i] === 3;
    for (let i = 0; i < N; i++) { const r = [pos[3 * i] - ap[0], pos[3 * i + 1] - ap[1], pos[3 * i + 2] - ap[2]]; TH[i] = Math.atan2(dot(r, a1), -dot(r, s1)) / D2R; }
    // epicardial LV free-wall nodes: candidate pacing sites
    const epi = []; for (let i = 0; i < N; i++) if (A.typ[i] === 1 && A.trans[i] <= 14) epi.push(i);
    const dTh = (a, b) => { let d = a - b; while (d > 180) d -= 360; while (d < -180) d += 360; return d; };
    function nearestEpi(th, zn) { let b = -1, bd = Infinity; for (const i of epi) { const d = (dTh(TH[i], th) / 6) ** 2 + ((A.zn[i] - zn) / 2.5) ** 2; if (d < bd) { bd = d; b = i; } } return b; }
    // smooth epicardial surface lookup: mean position of epi nodes per (theta, zn) cell
    const GT = 72, GZ = 40, cell = new Float32Array(GT * GZ * 4);
    for (const i of epi) { const t = Math.floor(((TH[i] + 180) / 360) * GT) % GT, z = Math.min(GZ - 1, Math.floor(A.zn[i] / 100 * GZ)), o = (z * GT + t) * 4; cell[o] += pos[3 * i]; cell[o + 1] += pos[3 * i + 1]; cell[o + 2] += pos[3 * i + 2]; cell[o + 3]++; }
    const filled = c => cell[c * 4 + 3] > 0;
    for (let z = 0; z < GZ; z++) for (let t = 0; t < GT; t++) { const c = z * GT + t; if (filled(c)) continue; // borrow the nearest filled cell
      for (let r = 1; r < GT; r++) { let hit = -1; for (const [dz, dt] of [[0, r], [0, -r], [r, 0], [-r, 0], [r, r], [-r, -r], [r, -r], [-r, r]]) { const zz = z + dz, tt = ((t + dt) % GT + GT) % GT; if (zz < 0 || zz >= GZ) continue; const cc = zz * GT + tt; if (cell[cc * 4 + 3] > 0) { hit = cc; break; } } if (hit >= 0) { for (let k = 0; k < 3; k++) cell[c * 4 + k] = cell[hit * 4 + k] / cell[hit * 4 + 3]; cell[c * 4 + 3] = -1; break; } } }
    const cellPos = c => cell[c * 4 + 3] > 0 ? [cell[c * 4] / cell[c * 4 + 3], cell[c * 4 + 1] / cell[c * 4 + 3], cell[c * 4 + 2] / cell[c * 4 + 3]] : [cell[c * 4], cell[c * 4 + 1], cell[c * 4 + 2]];
    function surf(th, zn) { // bilinear
      const ft = ((th + 180) / 360) * GT - 0.5, fz = Math.max(0, Math.min(GZ - 1.001, zn / 100 * GZ - 0.5));
      const t0 = Math.floor(ft), z0 = Math.floor(fz), u = ft - t0, v = fz - z0, w = (z, t) => cellPos(z * GT + ((t % GT) + GT) % GT);
      const a = w(z0, t0), b = w(z0, t0 + 1), c = w(z0 + 1, t0), d = w(z0 + 1, t0 + 1);
      return [0, 1, 2].map(k => (a[k] * (1 - u) + b[k] * u) * (1 - v) + (c[k] * (1 - u) + d[k] * u) * v);
    }
    // vein paths: CS trunk in the AV groove from the ostium, then down the branch toward the apex
    function path(bk) {
      const b = BRANCHES[bk], pts = [], dir = b.th0 > OSTIUM ? 1 : -1;
      for (let th = OSTIUM; dir > 0 ? th < b.th0 : th > b.th0; th += 2 * dir) pts.push({ th, zn: GROOVE });
      const bs = pts.length;
      for (let zn = GROOVE; zn >= b.zmin; zn -= 1) pts.push({ th: b.th0 + b.drift * (GROOVE - zn), zn });
      let s = 0; pts.forEach((p, i) => { p.p = surf(p.th, p.zn); if (i) { const q = pts[i - 1].p; s += Math.hypot(p.p[0] - q[0], p.p[1] - q[1], p.p[2] - q[2]); } p.s = s; });
      pts.bs = bs; return pts;
    }
    const PATHS = {}; for (const k in BRANCHES) PATHS[k] = path(k);
    const atS = (P, s) => { s = Math.max(0, Math.min(P[P.length - 1].s, s)); let i = 1; while (i < P.length - 1 && P[i].s < s) i++; const a = P[i - 1], b = P[i], f = (s - a.s) / Math.max(b.s - a.s, 1e-6); return { th: a.th + f * (b.th - a.th), zn: a.zn + f * (b.zn - a.zn), p: [0, 1, 2].map(k => a.p[k] + f * (b.p[k] - a.p[k])), s }; };
    function electrodes(cfg) { // tip depth 0..100 % of the branch below the AV groove
      const P = PATHS[cfg.branch], M = MODELS[cfg.model], b0 = P[P.bs].s, bl = P[P.length - 1].s - b0, tip = b0 + 6 + (bl - 6) * cfg.depth / 100;
      const E = {}; for (const n of ELS) { const q = atS(P, tip - (n === 'D1' ? 0 : M[n])); q.node = nearestEpi(q.th, q.zn); q.trunk = q.zn >= GROOVE - 0.5; E[n] = q; }
      return E;
    }
    // RV lead at the RV apex (endocardium); RV coil in the mid RV cavity side of the free wall
    let rv = -1, rvz = Infinity; for (let i = 0; i < N; i++) if (A.typ[i] === 2 && A.endo[i] && A.zn[i] < rvz && Math.abs(TH[i]) > 120) { rvz = A.zn[i]; rv = i; }
    let rvCoil = [0, 0, 0], nc = 0; for (let i = 0; i < N; i++) if (A.typ[i] === 2 && A.endo[i] && A.zn[i] > 30 && A.zn[i] < 60) { for (let k = 0; k < 3; k++) rvCoil[k] += pos[3 * i + k]; nc++; } rvCoil = rvCoil.map(v => v / Math.max(1, nc));
    const npos = i => [pos[3 * i], pos[3 * i + 1], pos[3 * i + 2]];

    // ------------------------------------------------------------ simulation
    const VN = []; for (let i = 0; i < N; i++) if (isVent(i)) VN.push(i);
    const LVN = VN.filter(isLV);
    // QRS end = 99% of the ventricular mass activated (a last 1% pocket adds almost nothing to the surface QRS)
    const hist = new Uint32Array(1200);
    function stats(at, t0) { let mx = -Infinity, mn = Infinity, s = 0, s2 = 0, n = 0, nv = 0; hist.fill(0);
      for (const i of VN) { const t = at[i]; if (!isFinite(t)) continue; if (t > mx) mx = t; if (t < mn) mn = t; hist[Math.min(1199, Math.max(0, Math.floor(t)))]++; nv++; }
      let c = 0, p99 = mx; const lim = 0.99 * nv; for (let b = 0; b < 1200; b++) { c += hist[b]; if (c >= lim) { p99 = b + 1; break; } }
      for (const i of LVN) { const t = at[i]; if (!isFinite(t)) continue; s += t; s2 += t * t; n++; } const m = s / n;
      const on = Math.min(mn, t0); return { qrs: p99 - on, on, end: p99, vmax: mx, vmin: mn, sd: Math.sqrt(Math.max(0, s2 / n - m * m)) }; }
    // base: { e: engine scenario, atria: bool }. pacing: { sav, vv (ms, + = LV first), rv: bool, lv: [{node, dt}] }
    function params(base, intrinsic) { const p = HE.baseParams(H, base.e); if (!intrinsic || !base.atria || base.av === false) p.cv[HE.CL.AVN] = 0; return p; }
    function pacedAT(base, src, intrinsic) { // one activation solve: sinus (if atria and intrinsic conduction allowed) + pacing sources
      const p = params(base, intrinsic); if (base.atria) for (const x of HE.sinusSources(H)) p.sources.push(x);
      if (intrinsic && (!base.atria || base.av === false)) p.sources.push([H.N + 3, 0]); // no conducted sinus beat (AF, flutter, AV block): His-bundle beat
      for (const x of src) p.sources.push(x); return HE.solve(H, p);
    }
    function sources(base, cfg, E) {
      const out = [], t0 = cfg.sav, lvT = t0 + (cfg.vv > 0 ? 0 : -cfg.vv), rvT = t0 + (cfg.vv > 0 ? cfg.vv : 0);
      if (cfg.mode === 'biv' || cfg.mode === 'rv') out.push({ kind: 'rv', node: rv, t: rvT, cath: npos(rv), an: npos(rv).map((v, k) => v + (rvCoil[k] - v) * 0.15) });
      if (cfg.mode === 'biv' || cfg.mode === 'lv') {
        const add = (vec, t, kind) => { const [c, a] = vec.split('-'); out.push({ kind, node: E[c].node, t, cath: E[c].p, an: a === 'RV coil' ? rvCoil : E[a].p, el: c, uni: a === 'RV coil' }); };
        add(cfg.vec, lvT, 'lv1'); if (cfg.mpp) add(cfg.vec2, lvT + cfg.d12, 'lv2');
      }
      return out;
    }
    function run(base, cfg) {
      const E = electrodes(cfg);
      if (cfg.mode === 'intrinsic') { const at = pacedAT(base, [], true), r = HE.finish(H, base.e, at); return { r, at, E, src: [], terr: null, t0: r.vmin, st: stats(at, r.vmin) }; }
      const src = sources(base, cfg, E);
      const at = pacedAT(base, src.map(x => [x.node, x.t]), cfg.intrinsic);
      const r = HE.finish(H, base.e, at);
      // who activated each ventricular node first: separate solves per source (and intrinsic conduction)
      const parts = src.map(x => ({ kind: x.kind, at: (() => { const p = params(base, false); p.sources.push([x.node, x.t]); return HE.solve(H, p); })() }));
      if (cfg.intrinsic && base.atria) parts.push({ kind: 'intr', at: pacedAT(base, [], true) });
      const terr = new Uint8Array(N).fill(255); for (const i of VN) { let b = 255, bt = Infinity; parts.forEach((q, k) => { if (q.at[i] < bt) { bt = q.at[i]; b = k; } }); terr[i] = b; }
      const share = parts.map((q, k) => { let n = 0; for (const i of VN) if (terr[i] === k) n++; return { kind: q.kind, frac: n / VN.length }; });
      const t0 = Math.min(...src.map(x => x.t)); addSpikes(r, src);
      return { r, at, E, src, terr, kinds: parts.map(q => q.kind), share, t0, st: stats(at, t0) };
    }
    function addSpikes(r, src) { // stimulus artefacts: dipole from cathode to anode; bipolar small, unipolar (to coil) larger
      const L = r.ecg.leads, el = H.electrodes, c60 = 0.5, s60 = Math.sqrt(3) / 2;
      for (const x of src) {
        const d = [0, 1, 2].map(k => x.an[k] - x.cath[k]), g = x.uni ? 0.06 : 0.035, b = Math.round(x.t);
        const lim = { I: d[0], II: c60 * d[0] - s60 * d[1], III: -c60 * d[0] - s60 * d[1] };
        const v = { I: lim.I * g, II: lim.II * g, III: lim.III * g }; v.aVR = -(v.I + v.II) / 2; v.aVL = (v.I - v.III) / 2; v.aVF = (v.II + v.III) / 2;
        ['V1', 'V2', 'V3', 'V4', 'V5', 'V6'].forEach(nm => { const e = el[nm], ra = Math.hypot(e[0] - x.an[0], e[1] - x.an[1], e[2] - x.an[2]), rc = Math.hypot(e[0] - x.cath[0], e[1] - x.cath[1], e[2] - x.cath[2]); v[nm] = (x.uni ? 260 : 160) * (1 / ra - 1 / rc); });
        for (const k in v) { const a = L[k]; if (!a) continue; const amp = Math.max(-3, Math.min(3, v[k])); if (b >= 0 && b < a.length) a[b] += amp; if (b + 1 < a.length) a[b + 1] += amp * 0.35; }
      }
    }
    // quick BiV metrics for a set of LV nodes (no ECG): used for the suggestions, the segment boxes and the heatmap
    function quick(base, lvNodes, dts, sav) { // sav: paced AV delay with intrinsic conduction allowed (SyncAV); null = paced only
      const fuse = sav != null && base.atria, t0 = fuse ? sav : 0, p = params(base, fuse);
      if (fuse) for (const x of HE.sinusSources(H)) p.sources.push(x);
      p.sources.push([rv, t0]); lvNodes.forEach((n, k) => p.sources.push([n, t0 + ((dts && dts[k]) || 0)])); return stats(HE.solve(H, p), t0);
    }
    function rvOnly(base) { const p = params(base, false); p.sources.push([rv, 0]); const at = HE.solve(H, p); return { at, qrs: stats(at, 0).qrs }; }

    return { TH, epi, VN, LVN, rv, rvCoil, PATHS, electrodes, nearestEpi, surf, run, quick, rvOnly, isLV, npos };
  }
  // best placements: every branch x tip depth x cathode (single site), then MultiPoint pairs >= 30 mm apart in the top branches
  async function suggest(M, base, sav, onProgress) {
    const score = (q, all) => q.qrs + 1.0 * q.sd; // ms: paced QRS plus LV activation spread
    const res = []; let n = 0;
    for (const k in BRANCHES) for (let d = 0; d <= 100; d += 10) {
      const cfg = { model: '1458Q', branch: k, depth: d }, E = M.electrodes(cfg);
      for (const c of ELS) { if (E[c].trunk) continue; const q = M.quick(base, [E[c].node], null, sav); res.push({ k, d, c, q, v: score(q) }); }
      if (++n % 8 === 0) { onProgress && onProgress(n / 66 * 0.8); await new Promise(r => setTimeout(r, 0)); }
    }
    res.sort((a, b) => a.v - b.v);
    const picks = []; for (const r of res) { if (picks.some(p => p.k === r.k)) continue; picks.push(r); if (picks.length === 2) break; }
    // MultiPoint in the two best branches
    const mp = []; const pairs = [['D1', 'M3'], ['D1', 'P4'], ['M2', 'P4']];
    for (const k of picks.map(p => p.k)) for (let d = 0; d <= 100; d += 10) { const E = M.electrodes({ model: '1458Q', branch: k, depth: d });
      for (const [a, b] of pairs) { if (E[a].trunk || E[b].trunk) continue; const q = M.quick(base, [E[a].node, E[b].node], [0, 5], sav); mp.push({ k, d, a, b, q, v: score(q) }); } await new Promise(r => setTimeout(r, 0)); }
    mp.sort((x, y) => x.v - y.v);
    onProgress && onProgress(1);
    const anode = c => ({ D1: 'M2', M2: 'P4', M3: 'M2', P4: 'M2' })[c];
    const out = picks.map(p => ({ cfg: { model: '1458Q', branch: p.k, depth: p.d, vec: p.c + '-' + anode(p.c), mpp: false }, q: p.q }));
    const m = mp[0];
    if (m) out.push({ cfg: { model: '1458Q', branch: m.k, depth: m.d, vec: m.a + '-' + anode(m.a), mpp: true, vec2: m.b + '-' + (m.b === 'P4' ? 'M2' : 'M2'), d12: 5 }, q: m.q });
    else { const r = res.find(x => !picks.some(p => p.k === x.k)); out.push({ cfg: { model: '1458Q', branch: r.k, depth: r.d, vec: r.c + '-' + anode(r.c), mpp: false }, q: r.q }); }
    return out;
  }
  const api = { MODELS, VECS, ELS, BRANCHES, WALLS, wallOf, levelOf, segName, create, suggest };
  if (typeof module !== 'undefined') module.exports = api; else root.CRTModel = api;
})(this);
