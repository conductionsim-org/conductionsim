// Cardiac conduction + forward ECG engine (lightweight, eikonal-graph model)
// Units: real-scale mm and ms (model geometry scaled by K). Velocities in mm/ms (= m/s).
(function (root) {
  'use strict';
  const K = 1.5; // model-mm -> real-mm (heart mesh is ~2/3 adult size)
  // classes
  const CL = { VM: 0, AM: 1, BB: 2, CT: 3, AVN: 4, HIS: 5, RBB: 6, LBB: 7, LAF: 8, LPF: 9, LSF: 10, PRV: 11, PLV: 12, MB: 13, PMJA: 14, PMJR: 15, AIN: 16, FP: 17, SP: 18, PIA: 19, FO: 20, PCT: 21 };
  const CS2CL = { 1: CL.AVN, 2: CL.HIS, 3: CL.RBB, 4: CL.LBB, 5: CL.LAF, 6: CL.LPF, 7: CL.LSF, 8: CL.PRV, 9: CL.PLV, 10: CL.MB };
  const NCL = 22;

  function defaults() {
    const cv = new Float32Array(NCL), dl = new Float32Array(NCL);
    cv[CL.VM] = 0.6;   // working ventricular myocardium (Stephenson 2017 used ~0.71 m/s; effective isotropic ~0.6)
    cv[CL.AM] = 1.15;   // atrial myocardium
    cv[CL.BB] = 1.8;   // Bachmann's bundle
    cv[CL.CT] = 1.4;   // crista terminalis
    // atrial preferential pathways (Tretter et al., Heart Rhythm 2026): parallel-aggregated working myocardium, not
    // insulated tracts, so only moderately faster than the surrounding wall; the fibro-fatty floor of the oval fossa is slow
    cv[CL.FP] = 1.6;   // fast pathway: superior rim of the oval fossa -> muscular buttress -> AV node
    cv[CL.SP] = 0.9;   // slow pathway: tricuspid vestibule, cavotricuspid and septal isthmus -> AV node
    cv[CL.PIA] = 1.15; // posterior interatrial route (posterior rim of the fossa, Waterston's groove)
    cv[CL.FO] = 0.35;  // floor of the oval fossa (primary septum)
    cv[CL.PCT] = 1.3;  // pectinate muscles
    cv[CL.AVN] = 1e9; dl[CL.AVN] = 60; // AV nodal delay (set from PR)
    cv[CL.HIS] = 1.5;
    // bundle branches and fascicles 3 m/s, Purkinje 2.5 m/s: set so the model matches activation timing measured in human
    // hearts - His-to-ventricle 41 ms (normal human HV 35-55 ms); left septum first, left free wall within ~8 ms and the
    // right ventricle 10 ms after the onset of left ventricular activation (Durrer et al., Circulation 1970, 7 isolated
    // human hearts: three LV endocardial areas at 0-5 ms, RV 5-10 ms later, posterobasal LV last)
    cv[CL.RBB] = 3.0; cv[CL.LBB] = 3.0; cv[CL.LAF] = 3.0; cv[CL.LPF] = 3.0; cv[CL.LSF] = 3.0; cv[CL.MB] = 3.0;
    cv[CL.PRV] = 2.5; cv[CL.PLV] = 2.5;
    cv[CL.PMJA] = 1e9; dl[CL.PMJA] = 3;  // antegrade Purkinje-muscle junction delay
    cv[CL.PMJR] = 1e9; dl[CL.PMJR] = 45; // limited retrograde Purkinje engagement (source-sink mismatch)  // retrograde (muscle->Purkinje)
    cv[CL.AIN] = 1e9; dl[CL.AIN] = 0;
    return { cv, dl };
  }

  function create(A) {
    const N = A.typ.length, shp = A.shp, hv = A.hv * K;
    const lo = A.lo;
    const pos = new Float32Array(N * 3);
    const key = new Map();
    // oval fossa floor: septal nodes inside the ellipse given in the asset header (model mm)
    const fo = new Uint8Array(N);
    if (A.fossa) { const F = A.fossa;
      for (let i = 0; i < N; i++) { if (A.typ[i] !== 6) continue; const q = [0, 1, 2].map(k => A.lo[k] + (A.idx[3 * i + k] + 0.5) * A.hv - F.c[k]);
        const u = (q[0] * F.eV[0] + q[1] * F.eV[1] + q[2] * F.eV[2]) / F.r[0], w = (q[0] * F.eA[0] + q[1] * F.eA[1] + q[2] * F.eA[2]) / F.r[1]; if (u * u + w * w < 1) fo[i] = 1; } }
    for (let i = 0; i < N; i++) {
      const a = A.idx[3 * i], b = A.idx[3 * i + 1], c = A.idx[3 * i + 2];
      pos[3 * i] = (lo[0] + (a + 0.5) * A.hv) * K; pos[3 * i + 1] = (lo[1] + (b + 0.5) * A.hv) * K; pos[3 * i + 2] = (lo[2] + (c + 0.5) * A.hv) * K;
      key.set((a * shp[1] + b) * shp[2] + c, i);
    }
    const M = A.cs_pos.length / 3;
    const cpos = new Float32Array(M * 3);
    for (let i = 0; i < M * 3; i++) cpos[i] = A.cs_pos[i] / 10 * K;
    const NN = N + M;
    // ---- build edge lists
    const E = []; // [from,to,len,cls]
    const isV = t => t >= 1 && t <= 3;
    const nbr = []; // voxel neighbour list for gradients
    const fastSet = new Map();
    for (let k = 0; k < A.fast.length; k += 3) {
      const a = A.fast[k], b = A.fast[k + 1], c = A.fast[k + 2];
      fastSet.set(a * 100000 + b, c); fastSet.set(b * 100000 + a, c);
    }
    for (let i = 0; i < N; i++) {
      const a = A.idx[3 * i], b = A.idx[3 * i + 1], c = A.idx[3 * i + 2];
      const ti = A.typ[i];
      const list = [];
      for (let da = -1; da <= 1; da++) for (let db = -1; db <= 1; db++) for (let dc = -1; dc <= 1; dc++) {
        if (!da && !db && !dc) continue;
        const j = key.get(((a + da) * shp[1] + (b + db)) * shp[2] + (c + dc));
        if (j === undefined) continue;
        const tj = A.typ[j];
        if (isV(ti) !== isV(tj)) continue;
        list.push(j);
        const len = hv * Math.sqrt(da * da + db * db + dc * dc);
        let cls = isV(ti) ? CL.VM : CL.AM;
        const f = fastSet.get(i * 100000 + j);
        if (f === 1) cls = CL.BB; else if (f === 2 || f === 3) cls = CL.CT; else if (f === 4) cls = CL.SP; else if (f === 5) cls = CL.FP; else if (f === 6) cls = CL.PIA; else if (f === 8) cls = CL.PCT;
        else if (!isV(ti) && fo[i] && fo[j]) cls = CL.FO;
        E.push([i, j, len, cls]);
      }
      nbr.push(Int32Array.from(list));
    }
    // fast pathway edges might connect non-adjacent? they are adjacent voxels (path in 26-neigh) - already handled
    for (let k = 0; k < A.cs_e.length; k += 2) {
      const a = A.cs_e[k], b = A.cs_e[k + 1], cls = CS2CL[A.cs_c[k / 2]];
      const dx = cpos[3 * a] - cpos[3 * b], dy = cpos[3 * a + 1] - cpos[3 * b + 1], dz = cpos[3 * a + 2] - cpos[3 * b + 2];
      const len = Math.sqrt(dx * dx + dy * dy + dz * dz);
      E.push([N + a, N + b, len, cls]);
      if (cls !== CL.AVN) E.push([N + b, N + a, len, cls]); // His-Purkinje conducts both ways; AVN antegrade only by default
    }
    for (let k = 0; k < A.cs_link.length; k += 3) {
      const c = A.cs_link[k], v = A.cs_link[k + 1], kind = A.cs_link[k + 2];
      if (kind === 0) E.push([v, N + c, 0, CL.AIN]);
      else { E.push([N + c, v, 0, CL.PMJA]); E.push([v, N + c, 0, CL.PMJR]); }
    }
    // CSR
    const deg = new Int32Array(NN + 1);
    for (const e of E) deg[e[0] + 1]++;
    for (let i = 0; i < NN; i++) deg[i + 1] += deg[i];
    const eto = new Int32Array(E.length), elen = new Float32Array(E.length), ecl = new Uint8Array(E.length);
    const fill = deg.slice(0, NN);
    for (const e of E) { const p = fill[e[0]]++; eto[p] = e[1]; elen[p] = e[2]; ecl[p] = e[3]; }
    // which CS edges belong to which class for display
    const csCls = new Uint8Array(M); // class of edge leading into node
    for (let k = 0; k < A.cs_e.length; k += 2) csCls[A.cs_e[k + 1]] = A.cs_c[k / 2];
    // ventricular centroid
    let cx = 0, cy = 0, cz = 0, nv = 0;
    for (let i = 0; i < N; i++) if (isV(A.typ[i])) { cx += pos[3 * i]; cy += pos[3 * i + 1]; cz += pos[3 * i + 2]; nv++; }
    const Cv = [cx / nv, cy / nv, cz / nv];
    // place the (upright, display-style) anatomical model in situ: rotate about the antero-posterior axis so the
    // long axis points left-inferior-anterior (~45 deg in the frontal plane)
    const rot = rotMat(A.orient || { z: 0, x: 0 });
    const rotate = (arr, n) => { for (let i = 0; i < n; i++) { const x = arr[3 * i] - Cv[0], y = arr[3 * i + 1] - Cv[1], z = arr[3 * i + 2] - Cv[2];
      arr[3 * i] = Cv[0] + rot[0] * x + rot[1] * y + rot[2] * z; arr[3 * i + 1] = Cv[1] + rot[3] * x + rot[4] * y + rot[5] * z; arr[3 * i + 2] = Cv[2] + rot[6] * x + rot[7] * y + rot[8] * z; } };
    rotate(pos, N); rotate(cpos, M);
    const H = { A, N, M, NN, pos, cpos, deg, eto, elen, ecl, nbr, Cv, csCls, isV, K, CL, rot };
    H.electrodes = makeElectrodes(Cv);
    precomputeLeadFields(H);
    return H;
  }

  function rotMat(o) {
    const a = (o.z || 0) * Math.PI / 180, b = (o.x || 0) * Math.PI / 180;
    const Rz = [Math.cos(a), -Math.sin(a), 0, Math.sin(a), Math.cos(a), 0, 0, 0, 1];
    const Rx = [1, 0, 0, 0, Math.cos(b), -Math.sin(b), 0, Math.sin(b), Math.cos(b)];
    const m = new Array(9).fill(0);
    for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) for (let k = 0; k < 3; k++) m[3 * i + j] += Rx[3 * i + k] * Rz[3 * k + j];
    return m;
  }
  function makeElectrodes(C) {
    const Xm = C[0] - 35; // anatomical midline lies ~3.5 cm right of the ventricular centroid
    const y = C[1], z = C[2];
    const V2 = [Xm + 25, y + 30, z + 80], V4 = [Xm + 85, y - 15, z + 70];
    return {
      RA: [Xm - 150, y + 150, z - 20], LA: [Xm + 150, y + 150, z - 20], LL: [Xm + 20, y - 300, z - 20],
      V1: [Xm - 25, y + 30, z + 80], V2, V3: [(V2[0] + V4[0]) / 2, (V2[1] + V4[1]) / 2, (V2[2] + V4[2]) / 2 + 3], V4,
      V5: [Xm + 125, y - 15, z + 35], V6: [Xm + 145, y - 15, z - 10]
    };
  }
  const ELEC = ['RA', 'LA', 'LL', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];
  const LEADS = ['I', 'II', 'III', 'aVR', 'aVL', 'aVF', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];

  function precomputeLeadFields(H) {
    // Limb leads: Einthoven far-field (heart dipole projected on frontal lead axes).
    // Precordial leads: near-field potential of the dipole sources in an infinite homogeneous medium.
    const { N, pos } = H;
    const vol = Math.pow(H.A.hv * K, 3);
    const deff2 = 95 * 95; // effective heart-to-limb distance^2 (calibrates limb vs chest amplitude)
    const L = new Float32Array(9 * N * 3);
    // optional fitted heart orientation R (rotation of the heart about its ventricular centroid). Rotating the sources
    // by R is the same as keeping them and rotating the torso by R^T: limb-lead dipole axes become the rows of R and
    // the chest electrodes move to C + R^T (r - C).
    const R = H.orient || [1, 0, 0, 0, 1, 0, 0, 0, 1], C = H.Cv;
    for (let i = 0; i < N; i++) {
      const w = (H.A.typ[i] >= 4 ? 0.6 : 1.0) * vol;
      for (let e = 0; e < 3; e++) for (let q = 0; q < 3; q++) L[(e * N + i) * 3 + q] = w / deff2 * R[3 * e + q];
    }
    ['V1', 'V2', 'V3', 'V4', 'V5', 'V6'].forEach((nm, k) => {
      const e = 3 + k, r0 = H.electrodes[nm], d = [r0[0] - C[0], r0[1] - C[1], r0[2] - C[2]];
      const r = [0, 1, 2].map(j => C[j] + R[j] * d[0] + R[3 + j] * d[1] + R[6 + j] * d[2]);
      for (let i = 0; i < N; i++) {
        const dx = r[0] - pos[3 * i], dy = r[1] - pos[3 * i + 1], dz = r[2] - pos[3 * i + 2];
        const d2 = dx * dx + dy * dy + dz * dz, d3 = d2 * Math.sqrt(d2);
        const w = (H.A.typ[i] >= 4 ? 0.6 : 1.0) * vol / d3;
        const o = (e * N + i) * 3; L[o] = dx * w; L[o + 1] = dy * w; L[o + 2] = dz * w;
      }
    });
    H.LF = L;
  }

  // binary heap Dijkstra (multi-source)
  function solve(H, params) {
    const { NN, deg, eto, elen, ecl } = H;
    const cv = params.cv, dl = params.dl, blocked = params.blocked || null, slow = params.slow || null;
    const at = new Float32Array(NN).fill(Infinity);
    const heapI = new Int32Array(H.eto.length + 64), heapT = new Float32Array(H.eto.length + 64);
    let hs = 0;
    const push = (i, t) => { let k = hs++; while (k > 0) { const p = (k - 1) >> 1; if (heapT[p] <= t) break; heapI[k] = heapI[p]; heapT[k] = heapT[p]; k = p; } heapI[k] = i; heapT[k] = t; };
    const pop = () => { const ri = heapI[0], rt = heapT[0]; const li = heapI[--hs], lt = heapT[hs]; let k = 0; for (;;) { let c = 2 * k + 1; if (c >= hs) break; if (c + 1 < hs && heapT[c + 1] < heapT[c]) c++; if (heapT[c] >= lt) break; heapI[k] = heapI[c]; heapT[k] = heapT[c]; k = c; } heapI[k] = li; heapT[k] = lt; return [ri, rt]; };
    for (const [i, t] of params.sources) { if (t < at[i]) { at[i] = t; push(i, t); } }
    const done = new Uint8Array(NN);
    while (hs > 0) {
      const [u, t] = pop();
      if (done[u]) continue; done[u] = 1;
      if (blocked && blocked[u]) continue;
      for (let p = deg[u]; p < deg[u + 1]; p++) {
        const c = ecl[p]; const v = cv[c]; if (v <= 0) continue;
        const w = eto[p];
        const nt = t + (slow ? elen[p] / v * slow[p] : elen[p] / v) + dl[c];
        if (nt < at[w]) { at[w] = nt; push(w, nt); }
      }
    }
    return at;
  }

  function gradients(H, T) {
    // least-squares gradient of a time field over voxel neighbours; returns Float32Array N*3
    const { N, pos, nbr } = H;
    const g = new Float32Array(N * 3);
    for (let i = 0; i < N; i++) {
      const ti = T[i]; if (!isFinite(ti)) continue;
      let a11 = 0, a12 = 0, a13 = 0, a22 = 0, a23 = 0, a33 = 0, b1 = 0, b2 = 0, b3 = 0;
      const nb = nbr[i];
      for (let k = 0; k < nb.length; k++) {
        const j = nb[k], tj = T[j]; if (!isFinite(tj)) continue;
        const dx = pos[3 * j] - pos[3 * i], dy = pos[3 * j + 1] - pos[3 * i + 1], dz = pos[3 * j + 2] - pos[3 * i + 2], dt = tj - ti;
        a11 += dx * dx; a12 += dx * dy; a13 += dx * dz; a22 += dy * dy; a23 += dy * dz; a33 += dz * dz; b1 += dx * dt; b2 += dy * dt; b3 += dz * dt;
      }
      a11 += 1e-3; a22 += 1e-3; a33 += 1e-3;
      const c11 = a22 * a33 - a23 * a23, c12 = a13 * a23 - a12 * a33, c13 = a12 * a23 - a13 * a22;
      const c22 = a11 * a33 - a13 * a13, c23 = a12 * a13 - a11 * a23, c33 = a11 * a22 - a12 * a12;
      const det = a11 * c11 + a12 * c12 + a13 * c13;
      if (Math.abs(det) < 1e-9) continue;
      g[3 * i] = (c11 * b1 + c12 * b2 + c13 * b3) / det;
      g[3 * i + 1] = (c12 * b1 + c22 * b2 + c23 * b3) / det;
      g[3 * i + 2] = (c13 * b1 + c23 * b2 + c33 * b3) / det;
    }
    return g;
  }

  // Repolarisation: RT = AT + APD with apico-basal and right-left gradients, a monotonic transmural gradient with no
  // late midmural layer, and an inverse activation-recovery relation - all as measured in human hearts (Ramanathan 2006,
  // ECG imaging in healthy adults; Opthof 2017, isolated normal human hearts; Kloosterman 2025)
  function recovery(H, at, p) {
    const { N, A } = H;
    const rt = new Float32Array(N).fill(Infinity);
    let sum = 0, n = 0;
    for (let i = 0; i < N; i++) if (A.typ[i] <= 3 && isFinite(at[i])) { sum += at[i]; n++; }
    const meanAT = n ? sum / n : 0;
    for (let i = 0; i < N; i++) {
      if (!isFinite(at[i])) continue;
      const t = A.typ[i];
      let apd;
      if (t <= 3) {
        const zn = A.zn[i] / 100, tr = A.trans[i] / 100;
        apd = p.apdV + p.gAB * (zn - 0.5) + p.gTM * (tr - 0.5) - p.kAT * (at[i] - meanAT) + (t === 2 ? -p.dRV : 0) + (t === 3 ? p.gSep : 0);
        if (p.erW) apd -= p.erShort * p.erW[i];   // early repolarisation: loss of the epicardial AP dome (Zhang 2017)
      } else apd = p.apdA;
      rt[i] = at[i] + apd;
    }
    return rt;
  }

  // Early repolarisation substrate (Zhang et al., JACC EP 2017): epicardial regions with J-wave electrograms and
  // heterogeneous APD shortening (ARI 196 vs 235 ms; steep gradients at the region borders), no conduction change.
  // Weight per ventricular node: region membership (AHA segments) x epicardial depth x patchy variation.
  const ER_SEGS = { inferior: [4, 10, 15], lateral: [5, 6, 11, 12, 16], inferolateral: [4, 10, 15, 5, 6, 11, 12, 16] };
  function erWeights(H, er, wAll) {
    const { N, A, nbr } = H, segs = new Set(Array.isArray(er.segs) ? er.segs : ER_SEGS[er.region || 'inferolateral']);
    const w = new Float32Array(N);
    let seed = 9157; const rnd = () => { seed = (seed * 16807) % 2147483647; return seed / 2147483647; };
    let f = new Float32Array(N); for (let i = 0; i < N; i++) f[i] = rnd();
    for (let it = 0; it < 4; it++) { const g = new Float32Array(N); for (let i = 0; i < N; i++) { let sm = f[i], c = 1; for (const j of nbr[i]) { sm += f[j]; c++; } g[i] = sm / c; } f = g; }
    let lo = 1, hi = 0; for (let i = 0; i < N; i++) if (A.typ[i] <= 3) { lo = Math.min(lo, f[i]); hi = Math.max(hi, f[i]); }
    for (let i = 0; i < N; i++) {
      if (A.typ[i] > 3 || !segs.has(A.seg[i])) continue;
      const epi = Math.max(0, Math.min(1, (65 - A.trans[i]) / 45));          // full at the epicardium, none in the inner wall
      const patch = 0.55 + 0.45 * (f[i] - lo) / Math.max(1e-6, hi - lo);
      w[i] = epi * patch;
      if (wAll) wAll[i] = patch;
    }
    return w;
  }

  function sigd(x) { const e = Math.exp(-x); return e / ((1 + e) * (1 + e)); } // derivative of logistic

  function forwardECG(H, at, rt, opt) {
    const { N, A, LF } = H;
    const dt = opt.dt || 1, T = opt.T;
    const nb = Math.ceil(T / dt) + 1;
    const ga = gradients(H, at), gr = gradients(H, rt);
    const phi = [];
    const tauDv = 2.5, tauDa = 3.5, tauRv = opt.tauR || 28, tauRa = 30;
    for (let e = 0; e < 9; e++) {
      const hd = new Float64Array(nb), hr = new Float64Array(nb), hda = new Float64Array(nb), hra = new Float64Array(nb);
      for (let i = 0; i < N; i++) {
        if (!isFinite(at[i])) continue;
        const o = (e * N + i) * 3;
        const gd = LF[o] * ga[3 * i] + LF[o + 1] * ga[3 * i + 1] + LF[o + 2] * ga[3 * i + 2];
        const gR = LF[o] * gr[3 * i] + LF[o + 1] * gr[3 * i + 1] + LF[o + 2] * gr[3 * i + 2];
        const atr = A.typ[i] >= 4;
        const b1 = Math.round(at[i] / dt), b2 = Math.round(rt[i] / dt);
        if (b1 >= 0 && b1 < nb) (atr ? hda : hd)[b1] += gd;
        if (b2 >= 0 && b2 < nb) (atr ? hra : hr)[b2] += gR;
      }
      const out = new Float32Array(nb);
      const conv = (h, tau, sign, amp) => {
        const w = Math.ceil(6 * tau / dt);
        const ker = []; for (let k = -w; k <= w; k++) ker.push(sigd(k * dt / tau) / tau);
        for (let b = 0; b < nb; b++) { const v = h[b]; if (!v) continue; for (let k = -w; k <= w; k++) { const q = b + k; if (q >= 0 && q < nb) out[q] += sign * amp * v * ker[k + w]; } }
      };
      conv(hd, tauDv, 1, 1); conv(hr, tauRv, -1, 1); conv(hda, tauDa, 1, 1); conv(hra, tauRa, -1, 0.7);
      if (opt.notch) {   // phase-1 notch: source ~ grad(notch depth) during the notch window (epi > endo -> J wave)
        const { gn, n, t1, t2 } = opt.notch, win = new Float64Array(nb);
        for (let i = 0; i < N; i++) { if (!n[i] || !isFinite(at[i])) continue;
          const o = (e * N + i) * 3, w = LF[o] * gn[3 * i] + LF[o + 1] * gn[3 * i + 1] + LF[o + 2] * gn[3 * i + 2]; if (!w) continue;
          const a0 = at[i] + t1, a1 = Math.min(at[i] + t2, rt[i]);
          const b0 = Math.max(0, Math.floor((a0 - 12) / dt)), b1 = Math.min(nb - 1, Math.ceil((a1 + 25) / dt));
          for (let b = b0; b <= b1; b++) { const tt = b * dt; win[b] += w * (1 / (1 + Math.exp(-(tt - a0) / 2.5)) - 1 / (1 + Math.exp(-(tt - a1) / 7))); }
        }
        for (let b = 0; b < nb; b++) out[b] += win[b];
      }
      phi.push(out);
    }
    const [HX, HY, HZ, V1, V2, V3, V4, V5, V6] = phi;
    const L = {};
    const mk = f => { const o = new Float32Array(nb); for (let b = 0; b < nb; b++) o[b] = f(b); return o; };
    const c60 = 0.5, s60 = Math.sqrt(3) / 2;
    L.I = mk(b => HX[b]);
    L.II = mk(b => c60 * HX[b] - s60 * HY[b]);
    L.III = mk(b => -c60 * HX[b] - s60 * HY[b]);
    L.aVR = mk(b => -(L.I[b] + L.II[b]) / 2); L.aVL = mk(b => (L.I[b] - L.III[b]) / 2); L.aVF = mk(b => (L.II[b] + L.III[b]) / 2);
    [V1, V2, V3, V4, V5, V6].forEach((v, k) => { L['V' + (k + 1)] = v; });
    H.lastDipole = { HX, HY, HZ };
    const g = opt.gain || 1;
    for (const k in L) for (let b = 0; b < nb; b++) L[k][b] *= g;
    return { leads: L, dt, nb };
  }

  // lv: travel-time multiplier on all LV and septal myocardium (a failing left ventricle conducts slowly; the RV is spared)
  function septSlowEdges(H, k, lv) {
    lv = lv || 1; if (H._ss && H._ss.k === k && H._ss.lv === lv) return H._ss.m;
    const { N, pos, deg, eto } = H, A = H.A, tr = new Float32Array(N); for (let i = 0; i < N; i++) tr[i] = A.trans[i];
    const g = gradients(H, tr), m = new Float32Array(eto.length).fill(1);
    if (lv !== 1) for (let u = 0; u < N; u++) { if (A.typ[u] !== 1) continue; for (let p = deg[u]; p < deg[u + 1]; p++) { const w = eto[p]; if (w < N && A.typ[w] === 1) m[p] = lv; } }
    for (let u = 0; u < N; u++) { if (A.typ[u] !== 3) continue; let gx = g[3*u], gy = g[3*u+1], gz = g[3*u+2]; const gl = Math.hypot(gx, gy, gz); if (gl < 1e-6) continue; gx /= gl; gy /= gl; gz /= gl;
      for (let p = deg[u]; p < deg[u + 1]; p++) { const w = eto[p]; if (w >= N || A.typ[w] !== 3) continue;
        let dx = pos[3*w] - pos[3*u], dy = pos[3*w+1] - pos[3*u+1], dz = pos[3*w+2] - pos[3*u+2]; const dl = Math.hypot(dx, dy, dz) || 1; const c = (dx * gx + dy * gy + dz * gz) / dl;
        m[p] *= 1 + (k - 1) * c * c; } }
    H._ss = { k, lv, m }; return m;
  }

  // ---------- scenario construction
  function baseParams(H, s) {
    const d = defaults();
    const p = { cv: d.cv, dl: d.dl, sources: [], blocked: null };
    const CLs = H.CL;
    const cvScale = s.cvScale || 1;
    for (let c = 0; c < NCL; c++) if (d.cv[c] < 1e8) p.cv[c] *= cvScale;
    if (s.blocks) {
      if (s.blocks.RBB) p.cv[CLs.RBB] = 0;
      if (s.blocks.LBB) { p.cv[CLs.LBB] = 0; }
      if (s.blocks.LAF) p.cv[CLs.LAF] = 0;
      if (s.blocks.LPF) p.cv[CLs.LPF] = 0;
      if (s.blocks.AVN3) p.cv[CLs.AVN] = 0;
    }
    if (s.cvClass) for (const k in s.cvClass) p.cv[+k] = s.cvClass[k];
    if (s.myoCV) p.cv[CLs.VM] = s.myoCV;
    // slowed septal conduction (travel-time multiplier on interventricular-septum myocardium): transseptal conduction
    // lengthens in heart failure (Strik et al. 2013; van Stipdonk et al. 2015)
    // Slowing is across the septum only (along its wall-thickness direction, the gradient of the transmural coordinate):
    // the paced wave still runs along the septum at the normal speed. Per-edge travel-time multiplier 1 + (k-1)·cos².
    if ((s.septSlow && s.septSlow !== 1) || (s.lvSlow && s.lvSlow !== 1)) p.slow = septSlowEdges(H, s.septSlow || 1, s.lvSlow || 1);
    if (s.retro != null) p.dl[CLs.PMJR] = s.retro;
    p.dl[CLs.AVN] = s.avnDelay != null ? s.avnDelay : 60;
    // ventricular conduction scaled as a whole (His-Purkinje and working myocardium), atria untouched: used to fit the
    // model's QRS width to a recorded EKG
    if (s.vScale && s.vScale !== 1) for (const c of [CLs.VM, CLs.HIS, CLs.RBB, CLs.LBB, CLs.LAF, CLs.LPF, CLs.LSF, CLs.PRV, CLs.PLV, CLs.MB]) p.cv[c] *= s.vScale;
    return p;
  }

  // sinus node: an elongated node along the terminal groove with a crescent of exit sites down the crest and onto the
  // anterior SVC wall (Tretter et al. 2026; Li et al. 2023); asset pairs [node, delay x10 ms]
  function sinusSources(H) { const e = H.A.saEx; if (!e || !e.length) return [[H.A.sa, 0]]; return e.map(([n, d]) => [n, d / 10]); }
  // atrial exit of the fast pathway: the atrial node nearest the AV-node landmark (apex of Koch's triangle)
  function avnAtrialNode(H) {
    if (H._avnA != null) return H._avnA; const m = H.A.marks.avn.map(v => v * K); let b = -1, bd = Infinity;
    for (let i = 0; i < H.N; i++) { const t = H.A.typ[i]; if (t !== 4 && t !== 6) continue; const d = Math.hypot(H.pos[3*i] - m[0], H.pos[3*i+1] - m[1], H.pos[3*i+2] - m[2]); if (d < bd) { bd = d; b = i; } }
    return (H._avnA = b);
  }
  function simulate(H, s) {
    const p = baseParams(H, s);
    if (s.vonly) {
      // ventricular pacing with no atrial lead: the leads alone activate the ventricles (AV conduction cut, so neither
      // intrinsic conduction nor the atria take part)
      p.cv[H.CL.AVN] = 0; for (const x of s.pace || []) p.sources.push(x);
      return finish(H, s, solve(H, p));
    }
    if (s.rhythm === 'focal' || s.rhythm === 'vt' || s.rhythm === 'chb') {
      // ventricular focus / VT exit / escape: activation from chosen node(s); AV dissociation
      for (const i of s.focus) p.sources.push([i, 0]);
      if (s.pace) for (const x of s.pace) p.sources.push(x);   // device pacing (node, time ms)
      p.cv[H.CL.AVN] = 0;
      const atV = solve(H, p);
      // independent sinus activation of the atria (dissociated)
      const pa = baseParams(H, s); pa.cv[H.CL.AVN] = 0; for (const x of sinusSources(H)) pa.sources.push(x);
      const atA = solve(H, pa);
      const at = new Float32Array(H.NN).fill(Infinity);
      const atAtr = new Float32Array(H.NN).fill(Infinity);
      for (let i = 0; i < H.NN; i++) { if (i < H.N && H.A.typ[i] >= 4) atAtr[i] = atA[i]; else at[i] = atV[i]; }
      const r = finish(H, s, at);
      r.atAtr = atAtr; r.dissociated = true;
      return r;
    }
    if (s.rhythm === 'avnrt') {
      // typical (slow-fast) AV nodal re-entry: the circuit turns inside the AV node region, down the slow pathway and up
      // the fast pathway. Each turn sends the wave down the His bundle to the ventricles and, at nearly the same moment,
      // back up the fast pathway into the atria from the top of Koch's triangle, so the retrograde P wave falls at the
      // end of the QRS (pseudo-r' in V1, pseudo-S in II, III, aVF). AV node conduction is cut so the two halves stay apart.
      p.sources.push([H.N + 3, 0]); p.cv[H.CL.AVN] = 0;
      const atV = solve(H, p);
      const pa = baseParams(H, s); pa.cv[H.CL.AVN] = 0; pa.sources.push([avnAtrialNode(H), s.vaDelay != null ? s.vaDelay : 45]);
      const atA = solve(H, pa), at = new Float32Array(H.NN).fill(Infinity);
      for (let i = 0; i < H.NN; i++) at[i] = i < H.N && H.A.typ[i] >= 4 ? atA[i] : atV[i];
      return finish(H, s, at);
    }
    if (s.rhythm === 'atrial' && s.focus) p.sources.push([s.focus[0], 0]); else for (const x of sinusSources(H)) p.sources.push(x);
    if (s.pace) for (const x of s.pace) p.sources.push(x);   // device pacing: fuses with intrinsic conduction (earliest arrival wins)
    const at = solve(H, p);
    return finish(H, s, at);
  }

  function finish(H, s, at) {
    const N = H.N, A = H.A;
    let vmin = Infinity, vmax = -Infinity, amin = Infinity, amax = -Infinity;
    for (let i = 0; i < N; i++) {
      const t = at[i]; if (!isFinite(t)) continue;
      if (A.typ[i] <= 3) { if (t < vmin) vmin = t; if (t > vmax) vmax = t; } else { if (t < amin) amin = t; if (t > amax) amax = t; }
    }
    const rp = Object.assign({ apdV: 270, gAB: 18, gTM: 12, kAT: 0.6, dRV: 8, gSep: 10, apdA: 150 }, s.repol || {});
    let notch = null, erW = null;
    // notch: epicardial (Ito is an epicardial current); APD shortening: whole wall of the patch, so the T wave is not
    // dominated by a new transmural gradient while the steep borders between patches remain (Zhang 2017)
    if (s.er) { const wWall = new Float32Array(N); erW = erWeights(H, s.er, wWall); rp.erW = wWall; rp.erShort = s.er.apdShort != null ? s.er.apdShort : 40;
      const n = new Float32Array(N); for (let i = 0; i < N; i++) n[i] = (s.er.notch != null ? s.er.notch : 0.35) * erW[i];
      notch = { n, gn: gradients(H, n), t1: 12, t2: 55 }; }
    const rt = recovery(H, at, rp);
    let rmax = -Infinity; for (let i = 0; i < N; i++) if (A.typ[i] <= 3 && isFinite(rt[i]) && rt[i] > rmax) rmax = rt[i];
    const T = Math.ceil(rmax + 120);
    const ecg = forwardECG(H, at, rt, { T, dt: 1, gain: s.gain || H.gain || 1, tauR: s.tauR, notch });
    return { erW, at, rt, ecg, vmin, vmax, amin: isFinite(amin) ? amin : null, amax: isFinite(amax) ? amax : null, rmax, T };
  }

  // heart orientation for ECG fitting: angles in degrees about x (patient left), y (superior), z (anterior)
  function orientMat(o) {
    if (!o) return null; const r = d => (d || 0) * Math.PI / 180, a = r(o.x), b = r(o.y), c = r(o.z);
    const Rx = [1, 0, 0, 0, Math.cos(a), -Math.sin(a), 0, Math.sin(a), Math.cos(a)], Ry = [Math.cos(b), 0, Math.sin(b), 0, 1, 0, -Math.sin(b), 0, Math.cos(b)], Rz = [Math.cos(c), -Math.sin(c), 0, Math.sin(c), Math.cos(c), 0, 0, 0, 1];
    const mul = (P, Q) => { const m = new Array(9).fill(0); for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) for (let k = 0; k < 3; k++) m[3 * i + j] += P[3 * i + k] * Q[3 * k + j]; return m; };
    return mul(Rz, mul(Ry, Rx));
  }
  function setOrientation(H, o) {
    const key = o ? [o.x || 0, o.y || 0, o.z || 0].join(',') : '';
    if ((H.orientKey || '') === key) return false;
    H.orient = orientMat(o); H.orientKey = key; precomputeLeadFields(H); return true;
  }
  // re-run only the forward model (new orientation) on an existing activation / recovery
  function reforward(H, r, s) { return forwardECG(H, r.at, r.rt, { T: r.T, dt: 1, gain: (s && s.gain) || H.gain || 1, tauR: s && s.tauR }); }

  const api = { baseParams, sinusSources, setOrientation, reforward, orientMat, rotMat, create, solve, simulate, forwardECG, recovery, gradients, defaults, erWeights, ER_SEGS, LEADS, CL, K };
  if (typeof module !== 'undefined') module.exports = api; else root.HeartEngine = api;
})(this);
