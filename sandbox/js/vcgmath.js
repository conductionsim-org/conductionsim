// Frank X, Y, Z from a 12-lead median beat (Kors regression) and the beat's fiducial points.
// Axes: x = patient's left, y = inferior, z = ANTERIOR (Frank's Z is positive to the back and is negated here).
(function (root) {
  'use strict';
  const IN8 = ['I', 'II', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];
  // Kors et al., Eur Heart J 1990;11:1083 — coefficients for I, II, V1..V6
  const KX = [0.38, -0.07, -0.13, 0.05, -0.01, 0.14, 0.06, 0.54], KY = [-0.07, 0.93, 0.06, -0.02, -0.05, 0.06, -0.17, 0.13], KZ = [0.11, -0.23, -0.43, -0.06, -0.14, -0.20, -0.11, 0.31];
  function toXYZ(L) {
    const n = L.I.length, x = new Float64Array(n), y = new Float64Array(n), z = new Float64Array(n);
    for (let i = 0; i < n; i++) { let a = 0, b = 0, c = 0; for (let k = 0; k < 8; k++) { const v = L[IN8[k]][i]; a += KX[k] * v; b += KY[k] * v; c += KZ[k] * v; } x[i] = a; y[i] = b; z[i] = -c; }
    return { x, y, z };
  }
  // limb leads missing from a reading are rebuilt from the others; returns the inputs still missing
  function completeLimb(L) {
    const n = (L.I || L.II || L.III || L.V1 || []).length, mk = f => { const o = new Float64Array(n); for (let i = 0; i < n; i++) o[i] = f(i); return o; };
    if (!L.I && L.II && L.III) L.I = mk(i => L.II[i] - L.III[i]);
    if (!L.II && L.I && L.III) L.II = mk(i => L.I[i] + L.III[i]);
    if (!L.I && L.aVL && L.aVR) L.I = mk(i => L.aVL[i] - L.aVR[i]);
    if (!L.II && L.aVF && L.aVR) L.II = mk(i => (L.aVF[i] - 2 * L.aVR[i]) * 2 / 3);
    if (L.I && L.II) { const I = L.I, II = L.II;
      if (!L.III) L.III = mk(i => II[i] - I[i]); if (!L.aVR) L.aVR = mk(i => -(I[i] + II[i]) / 2); if (!L.aVL) L.aVL = mk(i => I[i] - II[i] / 2); if (!L.aVF) L.aVF = mk(i => II[i] - I[i] / 2); }
    return IN8.filter(k => !L[k]);
  }
  // P onset/end, QRS onset/end and T end (sample indices) from the reader's measurements
  function fiducials(m, n) {
    const fs = m.fs, ms = v => v / 1000 * fs, on = m.on, off = m.off;
    let pDur = null; const aw = m.aw && m.aw.leads; if (aw) { const d = Object.values(aw).map(q => q.pDur).filter(v => v > 30 && v < 200).sort((a, b) => a - b); if (d.length) pDur = d[d.length >> 1]; }
    const hasP = !!(m.pr > 0 && m.pPresent !== false);
    const pOn = hasP ? Math.max(0, Math.round(on - ms(m.pr))) : null, pOff = hasP ? Math.min(on - 2, Math.round(pOn + ms(pDur || 100))) : null;
    const qt = m.qt > 0 ? m.qt : 400 * Math.sqrt((m.rrMed || 60000 / (m.hr || 70)) / 1000);
    return { fs, on, off, pOn, pOff, tEnd: Math.min(n - 1, Math.round(on + ms(qt))), n };
  }
  // baseline: mean of the PR segment (or the 30 ms before QRS onset) removed from X, Y and Z
  function debase(xyz, f) {
    const a = f.pOff != null ? f.pOff + 1 : Math.max(0, f.on - Math.round(0.03 * f.fs)), b = Math.max(a + 1, f.on - 1);
    for (const k of ['x', 'y', 'z']) { const v = xyz[k]; let s = 0; for (let i = a; i < b; i++) s += v[i]; s /= (b - a); for (let i = 0; i < v.length; i++) v[i] -= s; }
  }
  const api = { toXYZ, completeLimb, fiducials, debase };
  if (typeof module !== 'undefined') module.exports = api; else root.VCGMath = api;
})(this);
