// 12-lead ECG paper/PDF digitiser: grid calibration, trace extraction, layout segmentation,
// beat detection, median beats and fiducial measurements.
(function (root) {
  'use strict';
  const LAYOUTS = {
    '3x4': { rows: [['I', 'aVR', 'V1', 'V4'], ['II', 'aVL', 'V2', 'V5'], ['III', 'aVF', 'V3', 'V6']] },
    '3x4+1': { rows: [['I', 'aVR', 'V1', 'V4'], ['II', 'aVL', 'V2', 'V5'], ['III', 'aVF', 'V3', 'V6'], ['II*']] },
    '3x4+2': { rows: [['I', 'aVR', 'V1', 'V4'], ['II', 'aVL', 'V2', 'V5'], ['III', 'aVF', 'V3', 'V6'], ['V1*'], ['II*']] },
    '3x4+3': { rows: [['I', 'aVR', 'V1', 'V4'], ['II', 'aVL', 'V2', 'V5'], ['III', 'aVF', 'V3', 'V6'], ['V1*'], ['II*'], ['V5*']] },
    '6x2': { rows: [['I', 'V1'], ['II', 'V2'], ['III', 'V3'], ['aVR', 'V4'], ['aVL', 'V5'], ['aVF', 'V6']] },
    '12x1': { rows: [['I'], ['II'], ['III'], ['aVR'], ['aVL'], ['aVF'], ['V1'], ['V2'], ['V3'], ['V4'], ['V5'], ['V6']] }
  };
  const LEADS = ['I', 'II', 'III', 'aVR', 'aVL', 'aVF', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];

  function masks(img) {
    const { width: W, height: Hh, data } = img;
    const n = W * Hh;
    const L = new Uint8Array(n), sat = new Uint8Array(n), red = new Int16Array(n);
    const hist = new Uint32Array(256);
    for (let i = 0, p = 0; i < n; i++, p += 4) {
      const r = data[p], g = data[p + 1], b = data[p + 2];
      const l = (0.299 * r + 0.587 * g + 0.114 * b) | 0;
      L[i] = l; const mx = Math.max(r, g, b), mn = Math.min(r, g, b); sat[i] = mx - mn; red[i] = r - (g + b) / 2;
      hist[l]++;
    }
    // paper level = mode of bright half; trace threshold via Otsu on pixels darker than paper-25
    let paper = 255, best = 0; for (let l = 128; l < 256; l++) if (hist[l] > best) { best = hist[l]; paper = l; }
    const lim = Math.max(60, paper - 25);
    let tot = 0, sum = 0; for (let l = 0; l < lim; l++) { tot += hist[l]; sum += l * hist[l]; }
    let wB = 0, sB = 0, bestV = -1, thr = 100;
    for (let t = 0; t < lim; t++) { wB += hist[t]; if (!wB) continue; const wF = tot - wB; if (!wF) break; sB += t * hist[t]; const mB = sB / wB, mF = (sum - sB) / wF; const v = wB * wF * (mB - mF) * (mB - mF); if (v > bestV) { bestV = v; thr = t; } }
    thr = Math.min(thr, paper - 60, 140);
    const trace = new Uint8Array(n), grid = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      const colored = sat[i] > 45 && red[i] > 25; // red/pink/orange grid ink
      if (L[i] <= thr && !(colored && L[i] > thr * 0.6)) trace[i] = 1;
      else if (L[i] < paper - 12 || colored) grid[i] = 1;
    }
    return { W, H: Hh, trace, grid, thr, paper };
  }

  function period(profile, minP, maxP) {
    const n = profile.length; let mean = 0; for (const v of profile) mean += v; mean /= n;
    const x = profile.map(v => v - mean);
    const ac = []; let a0 = 0; for (let i = 0; i < n; i++) a0 += x[i] * x[i];
    for (let lag = 0; lag <= maxP * 6 && lag < n / 2; lag++) { let s = 0; for (let i = 0; i + lag < n; i++) s += x[i] * x[i + lag]; ac.push(s / (a0 || 1)); }
    // find best small period: peak of ac in [minP,maxP] boosted by multiples
    let bestP = 0, bestS = -1;
    for (let p = minP; p <= maxP && p < ac.length; p++) {
      if (!(ac[p] > ac[p - 1] && ac[p] >= ac[p + 1])) continue;
      let sc = ac[p]; let k = 2, cnt = 1; while (k * p < ac.length && k <= 5) { sc += ac[Math.round(k * p)] || 0; k++; cnt++; }
      sc /= cnt; if (sc > bestS) { bestS = sc; bestP = p; }
    }
    // refine with parabolic interpolation
    if (bestP > 0 && bestP + 1 < ac.length) { const y0 = ac[bestP - 1], y1 = ac[bestP], y2 = ac[bestP + 1]; const d = (y0 - y2) / (2 * (y0 - 2 * y1 + y2) || 1); bestP += Math.max(-0.5, Math.min(0.5, d)); }
    return { p: bestP, score: bestS };
  }

  function gridScale(M) {
    const { W, H, grid } = M;
    const col = new Float64Array(W), row = new Float64Array(H);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x]) { col[x]++; row[y]++; }
    const a = period(Array.from(col), 3, Math.max(8, W / 60)), b = period(Array.from(row), 3, Math.max(8, H / 40));
    // the detected period may be the 5-mm box; prefer the 1-mm period if a fifth of it also scores
    let p = (a.p && b.p) ? (a.score >= b.score ? a.p : b.p) : (a.p || b.p);
    if (a.p && b.p && Math.abs(a.p - b.p) / Math.max(a.p, b.p) < 0.12) p = (a.p + b.p) / 2;
    return { pxPerMm: p, score: Math.max(a.score, b.score), cand: [a, b] };
  }

  function smooth(arr, w) { const o = new Float64Array(arr.length); let s = 0; const q = []; for (let i = 0; i < arr.length; i++) { s += arr[i]; q.push(arr[i]); if (q.length > w) s -= q.shift(); o[i - (w >> 1) >= 0 ? i - (w >> 1) : 0] = s / q.length; } return o; }

  function findRows(M, pxPerMm) {
    const { W, H, trace } = M;
    const prof = new Float64Array(H);
    let x0 = W, x1 = 0;
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (trace[y * W + x]) { prof[y]++; if (x < x0) x0 = x; if (x > x1) x1 = x; }
    const sm = smooth(prof, Math.max(3, Math.round(pxPerMm * 3)));
    const minSep = pxPerMm * 18;
    let mx = 0; for (const v of sm) if (v > mx) mx = v;
    const peaks = [];
    for (let y = 1; y < H - 1; y++) if (sm[y] >= sm[y - 1] && sm[y] > sm[y + 1] && sm[y] > mx * 0.18) peaks.push(y);
    peaks.sort((a, b) => sm[b] - sm[a]);
    const sel = [];
    for (const p of peaks) if (sel.every(q => Math.abs(q - p) > minSep)) sel.push(p);
    sel.sort((a, b) => a - b);
    // fit equally spaced rows (ECG printouts use a regular row pitch)
    let best = null;
    const norm = mx || 1;
    for (let R = 3; R <= 6; R++) {
      for (let d = 22 * pxPerMm; d <= 62 * pxPerMm; d += Math.max(1, pxPerMm * 0.5)) {
        for (let y0 = 8 * pxPerMm; y0 + (R - 1) * d < H - 6 * pxPerMm; y0 += Math.max(1, pxPerMm * 0.5)) {
          let sc = 0, mn = 1e9;
          for (let k = 0; k < R; k++) { const y = Math.round(y0 + k * d); let v = 0; for (let q = -2; q <= 2; q++) v = Math.max(v, sm[Math.min(H - 1, Math.max(0, y + q * Math.round(pxPerMm)))]); v /= norm; sc += v; mn = Math.min(mn, v); }
          // every row must carry trace; reward explaining more of the profile
          const score = mn > 0.22 ? sc : -1;
          if (score > 0 && (!best || score > best.score + 0.15)) best = { score, R, d, y0 };
        }
      }
    }
    let rows;
    if (best) { rows = []; for (let k = 0; k < best.R; k++) { const y = Math.round(best.y0 + k * best.d); let by = y, bv = -1; for (let q = y - Math.round(4 * pxPerMm); q <= y + Math.round(4 * pxPerMm); q++) if (q >= 0 && q < H && sm[q] > bv) { bv = sm[q]; by = q; } rows.push(by); } }
    else rows = sel;
    return { rows, prof: sm, x0, x1 };
  }

  // calibration pulses (1 mV squares) at row ends give exact baselines
  function findPulses(M, pxPerMm, x0, x1) {
    const { W, H, trace } = M; const found = [];
    const zones = [[x0, Math.min(x1, x0 + 14 * pxPerMm)], [Math.max(x0, x1 - 14 * pxPerMm), x1]];
    for (const [za, zb] of zones) {
      for (let x = Math.round(za); x <= zb; x++) {
        let y = 0;
        while (y < H) {
          if (!trace[y * W + x]) { y++; continue; }
          let e = y; while (e < H && trace[e * W + x]) e++;
          const len = e - y;
          if (len >= 6 * pxPerMm && len <= 13 * pxPerMm) {
            // calibration pulse has a flat top >= 3 mm long next to the vertical edge
            const flat = dir => { let c = 0; const L = Math.round(3.5 * pxPerMm); for (let k = 1; k <= L; k++) { const xx = x + dir * k; if (xx < 0 || xx >= W) break; if (trace[y * W + xx] || trace[(y + 1) * W + xx] || (y > 0 && trace[(y - 1) * W + xx])) c++; } return c / L; };
            if (flat(1) > 0.85 || flat(-1) > 0.85) found.push({ x, top: y, bot: e - 1, len });
          }
          y = e;
        }
      }
    }
    // cluster by bottom y
    found.sort((a, b) => a.bot - b.bot);
    const cl = [];
    for (const f of found) { const c = cl.find(c => Math.abs(c.bot - f.bot) < 3 * pxPerMm); if (c) { c.n++; c.len.push(f.len); c.bots.push(f.bot); } else cl.push({ bot: f.bot, n: 1, len: [f.len], bots: [f.bot] }); }
    return cl.filter(c => c.n >= 2).map(c => ({ y: medianOf(c.bots), len: medianOf(c.len) }));
  }

  // lead-change separator ticks at column boundaries mark row baselines
  function findTicks(M, pxPerMm, x0, x1) {
    const { W, H, trace } = M; const found = [];
    for (const f of [0.25, 0.5, 0.75]) {
      const xb = Math.round(x0 + (x1 - x0) * f);
      for (let x = xb - Math.round(2.5 * pxPerMm); x <= xb + Math.round(2.5 * pxPerMm); x++) {
        let y = 0;
        while (y < H) {
          if (!trace[y * W + x]) { y++; continue; }
          let e = y; while (e < H && trace[e * W + x]) e++;
          const len = e - y;
          if (len >= 2.5 * pxPerMm && len <= 9 * pxPerMm) {
            // isolated: the columns 2 px to the left/right must be mostly empty along this run
            let side = 0; for (let q = y; q < e; q++) { if (trace[q * W + x - 3]) side++; if (trace[q * W + x + 3]) side++; }
            if (side < len * 0.6) found.push({ f, y: (y + e) / 2 });
          }
          y = e;
        }
      }
    }
    found.sort((a, b) => a.y - b.y);
    const cl = [];
    for (const t of found) { const c = cl.find(c => Math.abs(c.y - t.y) < 4 * pxPerMm); if (c) { c.ys.push(t.y); c.fs.add(t.f); } else cl.push({ y: t.y, ys: [t.y], fs: new Set([t.f]) }); }
    return cl.filter(c => c.fs.size >= 2).map(c => ({ y: medianOf(c.ys) }));
  }

  function guessLayout(nrows) {
    return { 3: '3x4', 4: '3x4+1', 5: '3x4+2', 6: '3x4+3', 12: '12x1' }[nrows] || (nrows > 6 ? '12x1' : '3x4+1');
  }

  // extract a y(x) polyline from a horizontal band, following the trace
  function traceBand(M, yTop, yBot, x0, x1, yStart) {
    const { W, trace } = M; const out = new Float64Array(x1 - x0 + 1).fill(NaN);
    let prev = yStart;
    for (let x = x0; x <= x1; x++) {
      const runs = []; let inRun = false, rs = 0;
      for (let y = yTop; y <= yBot; y++) {
        const v = trace[y * W + x];
        if (v && !inRun) { inRun = true; rs = y; } else if (!v && inRun) { inRun = false; runs.push([rs, y - 1]); }
      }
      if (inRun) runs.push([rs, yBot]);
      if (!runs.length) continue;
      let best = null, bd = Infinity;
      for (const r of runs) { const d = prev < r[0] ? r[0] - prev : (prev > r[1] ? prev - r[1] : 0); if (d < bd) { bd = d; best = r; } }
      if (bd > (yBot - yTop) * 0.6) continue;
      let y;
      if (best[1] - best[0] > 3) y = Math.abs(best[0] - prev) > Math.abs(best[1] - prev) ? best[0] : best[1];
      else y = (best[0] + best[1]) / 2;
      out[x - x0] = y; prev = y;
    }
    // interpolate gaps
    let last = -1;
    for (let i = 0; i < out.length; i++) {
      if (!isNaN(out[i])) { if (last >= 0 && i - last > 1) for (let k = last + 1; k < i; k++) out[k] = out[last] + (out[i] - out[last]) * (k - last) / (i - last); last = i; }
    }
    let first = out.findIndex(v => !isNaN(v)); if (first < 0) return null;
    for (let i = 0; i < first; i++) out[i] = out[first];
    for (let i = last + 1; i < out.length; i++) out[i] = out[last];
    return out;
  }

  function medianOf(a) { const b = Array.from(a).filter(v => isFinite(v)).sort((x, y) => x - y); return b.length ? b[b.length >> 1] : 0; }

  function resample(arr, srcRate, dstRate) {
    const n = Math.floor(arr.length * dstRate / srcRate); const o = new Float64Array(n);
    for (let i = 0; i < n; i++) { const x = i * srcRate / dstRate; const k = Math.floor(x), f = x - k; o[i] = (arr[k] ?? arr[arr.length - 1]) * (1 - f) + (arr[k + 1] ?? arr[arr.length - 1]) * f; }
    return o;
  }

  function detrend(sig, fs) {
    // remove baseline wander with a two-stage median-like filter (moving percentile approx)
    const w = Math.round(0.6 * fs); const n = sig.length; const base = new Float64Array(n);
    const step = Math.max(1, Math.round(fs * 0.05));
    const knots = [];
    for (let c = 0; c < n; c += step) { const a = Math.max(0, c - w / 2), b = Math.min(n, c + w / 2); knots.push([c, medianOf(sig.subarray(a, b))]); }
    for (let i = 0, k = 0; i < n; i++) { while (k + 1 < knots.length && knots[k + 1][0] <= i) k++; const [c0, v0] = knots[k], [c1, v1] = knots[Math.min(k + 1, knots.length - 1)]; base[i] = c1 === c0 ? v0 : v0 + (v1 - v0) * (i - c0) / (c1 - c0); }
    const o = new Float64Array(n); for (let i = 0; i < n; i++) o[i] = sig[i] - base[i];
    return o;
  }

  function digitize(img, opt) {
    opt = opt || {};
    const M = masks(img);
    const gs = gridScale(M);
    const fr = findRows(M, gs.pxPerMm || 8);
    // sanity: trace span of a standard printout is ~250 mm (10 s @ 25 mm/s); grid autocorrelation may lock
    // onto 2x or 5x the 1-mm period, so test sub-multiples
    const span = fr.x1 - fr.x0, pxFromSpan = span / 252;
    let pxPerMm = opt.pxPerMm || 0, calNote = 'manual';
    if (!pxPerMm) {
      const cands = [];
      for (const c of gs.cand) if (c.p) for (const div of [1, 2, 5]) cands.push({ p: c.p / div, s: c.score });
      let best = null;
      for (const c of cands) { const mm = span / c.p; if (mm > 200 && mm < 300 && c.p >= 2.5) { const err = Math.abs(mm - 250); if (!best || err < best.err) best = { p: c.p, err }; } }
      if (best) { pxPerMm = best.p; calNote = 'grid'; } else { pxPerMm = pxFromSpan; calNote = 'trace-span'; }
    }
    const rowsInfo = findRows(M, pxPerMm);
    const pulses = findPulses(M, pxPerMm, fr.x0, fr.x1);
    const ticks = findTicks(M, pxPerMm, fr.x0, fr.x1);
    // merge cues: pulses and separator ticks (rhythm strips have no ticks; keep profile rows below the last tick)
    let cue = pulses.map(p => p.y);
    if (pulses.length < 3) for (const t of ticks) if (cue.every(y => Math.abs(y - t.y) > 12 * pxPerMm)) cue.push(t.y);
    cue.sort((a, b) => a - b);
    if (!opt.rows && cue.length >= 3) {
      const gaps = []; for (let i = 1; i < cue.length; i++) gaps.push(cue[i] - cue[i - 1]);
      const pitch = medianOf(gaps);
      for (const y of rowsInfo.rows) if (y - cue[cue.length - 1] > 0.6 * pitch) cue.push(y);
      rowsInfo.rows = cue;
    }
    if (opt.rows) rowsInfo.rows = opt.rows.slice();
    const pulseMm = pulses.length >= 3 ? medianOf(pulses.map(p => p.len)) / pxPerMm : null;
    const layoutName = opt.layout || guessLayout(rowsInfo.rows.length);
    const layout = LAYOUTS[layoutName];
    const speed = opt.speed || 25, gain = opt.gainMm || (pulseMm && pulseMm > 4 && pulseMm < 22 ? (Math.abs(pulseMm - 10) < 1.5 ? 10 : Math.abs(pulseMm - 5) < 1 ? 5 : Math.abs(pulseMm - 20) < 2 ? 20 : 10) : 10);
    const fs = 500;
    let rows = rowsInfo.rows.slice(0, layout.rows.length);
    while (rows.length < layout.rows.length) rows.push(rows.length ? rows[rows.length - 1] + 30 * pxPerMm : M.H / 2);
    // trace horizontal extent per row: trim calibration pulse (first/last ~6 mm if it contains a 10 mm step)
    const segs = {}; const debug = { rows, bands: [], cols: [], traces: [] };
    for (let r = 0; r < layout.rows.length; r++) {
      const y = rows[r];
      const yTop = Math.max(0, Math.round(r ? (rows[r - 1] + y) / 2 : y - 18 * pxPerMm));
      const yBot = Math.min(M.H - 1, Math.round(r < rows.length - 1 ? (rows[r + 1] + y) / 2 : y + 18 * pxPerMm));
      // horizontal extent with trace pixels in band
      let xs = M.W, xe = 0;
      for (let yy = yTop; yy <= yBot; yy++) for (let x = 0; x < M.W; x++) if (M.trace[yy * M.W + x]) { if (x < xs) xs = x; if (x > xe) xe = x; }
      if (xe - xs < 20 * pxPerMm) continue;
      const tr = traceBand(M, yTop, yBot, xs, xe, y);
      if (!tr) continue;
      // detect calibration pulses at ends: a plateau ~10 mm above baseline lasting 3-7 mm
      const cut = (fromStart) => {
        const lim = Math.round(8 * pxPerMm); let found = 0;
        for (let k = 0; k < lim && k < tr.length; k++) { const i = fromStart ? k : tr.length - 1 - k; if (y - tr[i] > 6 * pxPerMm) found = k + 1; }
        return found ? found + Math.round(1.5 * pxPerMm) : 0;
      };
      const c0 = cut(true), c1 = cut(false);
      const xa = xs + c0, xb = xe - c1;
      const names = layout.rows[r];
      const nc = names.length;
      const totalSec = (xb - xa) / pxPerMm / speed;
      debug.bands.push([yTop, yBot]);
      for (let c = 0; c < nc; c++) {
        const ca = Math.round(xa + (xb - xa) * c / nc), cb = Math.round(xa + (xb - xa) * (c + 1) / nc);
        const skip = Math.round(pxPerMm * 1.2);
        const a = ca + (c ? skip : 0) - xs, b = cb - (c < nc - 1 ? skip : 0) - xs;
        const part = tr.subarray(Math.max(0, a), Math.min(tr.length, b));
        const mv = new Float64Array(part.length);
        for (let i = 0; i < part.length; i++) mv[i] = (y - part[i]) / pxPerMm / gain;
        const src = pxPerMm * speed;
        let sig = resample(mv, src, fs);
        sig = detrend(sig, fs);
        { const k = [1, 2, 3, 2, 1], o = new Float64Array(sig.length); for (let i = 0; i < sig.length; i++) { let a = 0, w = 0; for (let j = -2; j <= 2; j++) { const q = i + j; if (q >= 0 && q < sig.length) { a += sig[q] * k[j + 2]; w += k[j + 2]; } } o[i] = a / w; } sig = o; }
        const nm = names[c];
        const t0 = (ca - xa + (c ? skip : 0)) / pxPerMm / speed; // seconds from strip start
        const key = nm.replace('*', '');
        const entry = { name: key, rhythm: nm.endsWith('*'), sig, t0, fs, rect: [ca, yTop, cb, yBot] };
        if (nm.endsWith('*')) (segs.rhythm = segs.rhythm || []).push(entry); else segs[key] = entry;
        debug.cols.push([ca, cb, yTop, yBot, nm, xa, r]);
      }
      debug.traces.push({ x0: xs, y: Array.from(tr), r });
      if (totalSec) debug.totalSec = totalSec;
    }
    return { M: { W: M.W, H: M.H, thr: M.thr, paper: M.paper }, pxPerMm, calNote, grid: gs, layout: layoutName, segs, fs, debug, pulses, ticks, gainMm: gain, speed, rows };
  }

  // ---------- beat detection & measurements
  function bandpass(sig, fs) {
    // simple derivative-based QRS energy (Pan-Tompkins style)
    const n = sig.length, d = new Float64Array(n);
    for (let i = 2; i < n - 2; i++) d[i] = (2 * sig[i + 1] + sig[i + 2] - sig[i - 2] - 2 * sig[i - 1]) / 8;
    const w = Math.round(0.12 * fs); const e = new Float64Array(n); let s = 0;
    for (let i = 0; i < n; i++) { s += d[i] * d[i]; if (i >= w) s -= d[i - w] * d[i - w]; e[i] = s / w; }
    return e;
  }
  function detectBeats(sig, fs) {
    const e = bandpass(sig, fs); const n = e.length;
    const sorted = Array.from(e).sort((a, b) => a - b); const hi = sorted[Math.floor(n * 0.98)] || 1;
    const thr = hi * 0.25;
    // dominant cycle length from the autocorrelation of QRS energy -> refractory period (rejects T/P waves)
    let refr = Math.round(0.22 * fs);
    { let mean = 0; for (let i = 0; i < n; i++) mean += e[i]; mean /= n; let a0 = 0; for (let i = 0; i < n; i++) a0 += (e[i] - mean) ** 2;
      let best = 0, bl = 0; const ac = [];
      for (let lag = Math.round(0.25 * fs); lag < Math.min(n * 0.6, 2.2 * fs); lag += 2) { let s = 0; for (let i = 0; i + lag < n; i += 2) s += (e[i] - mean) * (e[i + lag] - mean); ac.push([lag, s / a0]); }
      for (let k = 1; k < ac.length - 1; k++) if (ac[k][1] > ac[k - 1][1] && ac[k][1] >= ac[k + 1][1] && ac[k][1] > 0.25) { bl = ac[k][0]; best = ac[k][1]; break; }
      if (bl) refr = Math.round(Math.max(0.2 * fs, Math.min(0.8 * fs, 0.55 * bl))); }
    const cand = [];
    for (let i = 1; i < n - 1; i++) if (e[i] > thr && e[i] >= e[i - 1] && e[i] > e[i + 1]) cand.push(i);
    cand.sort((a, b) => e[b] - e[a]);
    const taken = [];
    for (const c of cand) if (taken.every(t => Math.abs(t - c) > refr)) taken.push(c);
    taken.sort((a, b) => a - b);
    // drop weak peaks (< 35% of the median peak energy)
    const med = taken.map(t => e[t]).sort((a, b) => a - b)[taken.length >> 1] || 0;
    const peaks = taken.filter(t => e[t] > 0.35 * med);
    // fiducial: point of max |signal| within the integration window preceding the energy peak
    const w = Math.round(0.12 * fs);
    return peaks.map(p => { let best = p, bv = -1; for (let k = Math.max(0, p - w); k <= Math.min(n - 1, p + Math.round(0.02 * fs)); k++) { const v = Math.abs(sig[k]); if (v > bv) { bv = v; best = k; } } return best; });
  }

  function measure(D) {
    const fs = D.fs, segs = D.segs;
    // rhythm source: rhythm strip II if present else concatenate column-aligned leads
    let rr = [], beatTimes = [];
    const rh = (segs.rhythm || []).find(s => s.name === 'II') || (segs.rhythm || [])[0];
    if (rh) {
      const b = detectBeats(rh.sig, fs); beatTimes = b.map(k => rh.t0 + k / fs);
    } else {
      // combine beats found in each column window using all leads in that column
      const cols = {};
      for (const nm of LEADS) { const s = segs[nm]; if (!s) continue; const key = s.t0.toFixed(2); (cols[key] = cols[key] || []).push(s); }
      for (const key in cols) {
        const ss = cols[key]; const n = Math.min(...ss.map(s => s.sig.length)); const comb = new Float64Array(n);
        for (const s of ss) { const sd = Math.sqrt(s.sig.reduce((a, v) => a + v * v, 0) / s.sig.length) || 1; for (let i = 0; i < n; i++) comb[i] += Math.abs(s.sig[i]) / sd; }
        const b = detectBeats(comb, fs); for (const k of b) beatTimes.push(ss[0].t0 + k / fs);
      }
      beatTimes.sort((a, b) => a - b);
    }
    for (let i = 1; i < beatTimes.length; i++) rr.push((beatTimes[i] - beatTimes[i - 1]) * 1000);
    const rrMed = rr.length ? medianOf(rr) : 1000;
    const rrMean = rr.length ? rr.reduce((a, b) => a + b, 0) / rr.length : 1000;
    const rrCV = rr.length > 2 ? Math.sqrt(rr.reduce((a, b) => a + (b - rrMean) ** 2, 0) / rr.length) / rrMean : 0;
    const hr = 60000 / rrMed;
    // median beats per lead aligned to beatTimes (refined per lead by local max slope alignment)
    const pre = Math.round(Math.min(0.45, rrMed / 1000 * 0.5) * fs), post = Math.round(Math.min(0.55, rrMed / 1000 * 0.75) * fs);
    const med = {};
    for (const nm of LEADS) {
      const s = segs[nm]; if (!s) continue;
      const acc = new Float64Array(pre + post), cnt = new Float64Array(pre + post); let nb = 0;
      for (const bt of beatTimes) {
        const k = Math.round((bt - s.t0) * fs); if (k - pre < 0 || k + post > s.sig.length) continue;
        for (let j = 0; j < pre + post; j++) { acc[j] += s.sig[k - pre + j]; cnt[j]++; } nb++;
      }
      if (!nb) {
        // fallback: single beat at max energy within lead
        const b = detectBeats(s.sig, fs); for (const k of b) { if (k - pre < 0 || k + post > s.sig.length) continue; for (let j = 0; j < pre + post; j++) { acc[j] += s.sig[k - pre + j]; cnt[j]++; } nb++; }
      }
      if (!nb) continue;
      const m = new Float64Array(pre + post); for (let j = 0; j < m.length; j++) m[j] = acc[j] / cnt[j];
      // baseline: PR/TP isoelectric estimate = median of first 15% of window
      const bl = medianOf(m.subarray(0, Math.max(5, Math.round(0.12 * m.length)))); for (let j = 0; j < m.length; j++) m[j] -= bl;
      med[nm] = { sig: m, nb };
    }
    const names = Object.keys(med); if (!names.length) return { ok: false, hr, rr, rrCV, beatTimes };
    const n = pre + post;
    // spatial velocity for QRS onset/offset
    const sv = new Float64Array(n);
    for (const nm of names) { const m = med[nm].sig; for (let j = 1; j < n - 1; j++) sv[j] += Math.abs(m[j + 1] - m[j - 1]); }
    let svmax = 0, imax = pre; for (let j = pre - Math.round(0.08 * fs); j < pre + Math.round(0.08 * fs); j++) if (sv[j] > svmax) { svmax = sv[j]; imax = j; }
    const svs = Array.from(sv).sort((a, b) => a - b); const svBase = svs[Math.floor(svs.length * 0.1)];
    const th = svBase + (svmax - svBase) * (rrMed < 500 ? 0.2 : 0.12), hold = Math.round(0.012 * fs);
    const onMin = Math.max(hold, imax - Math.round(0.12 * fs)), offMax = Math.min(n - hold, imax + Math.round(Math.min(0.2, rrMed / 1000 * 0.55) * fs));
    let on = imax; while (on > onMin && !(sv.slice(on - hold, on).every(v => v < th))) on--; on -= Math.round(hold / 2);
    { // magnitude-based onset guard (keeps P waves out of the QRS in slurred complexes)
      const mag = new Float64Array(n); for (const nm of names) { const mm = med[nm].sig; for (let j = 0; j < n; j++) mag[j] += Math.abs(mm[j]); }
      let mmax = 0; for (let j = on; j < Math.min(n, imax + Math.round(0.1 * fs)); j++) mmax = Math.max(mmax, mag[j]);
      let on2 = imax; while (on2 > on && mag[on2] > 0.2 * mmax) on2--;
      if (on2 - on > Math.round(0.02 * fs)) on = on2 - Math.round(0.01 * fs);
    }
    let off = imax; while (off < offMax && !(sv.slice(off, off + hold).every(v => v < th))) off++; off += Math.round(hold / 2);
    const qrs = (off - on) / fs * 1000;
    // net areas, amplitudes
    const area = {}, amp = {};
    for (const nm of names) {
      const m = med[nm].sig; let a = 0, mx = -1e9, mn = 1e9, imx = on, imn = on;
      for (let j = on; j <= off; j++) { a += m[j]; if (m[j] > mx) { mx = m[j]; imx = j; } if (m[j] < mn) { mn = m[j]; imn = j; } }
      area[nm] = a / fs * 1000; amp[nm] = { R: Math.max(0, mx), S: Math.min(0, mn), tR: (imx - on) / fs * 1000, tS: (imn - on) / fs * 1000 };
      // initial 40 ms and terminal 40 ms areas
      let ai = 0, at = 0; const w40 = Math.round(0.04 * fs);
      for (let j = on; j < Math.min(off, on + w40); j++) ai += m[j];
      for (let j = Math.max(on, off - w40); j <= off; j++) at += m[j];
      amp[nm].init = ai / fs * 1000; amp[nm].term = at / fs * 1000;
      // first 120 ms integral (Sapp 2017)
      let a120 = 0; for (let j = on; j < Math.min(n, on + Math.round(0.12 * fs)); j++) a120 += m[j]; amp[nm].int120 = a120 / fs * 1000;
      // notch: count local extrema of significant size inside QRS
      let ext = 0; for (let j = on + 2; j < off - 2; j++) { const d1 = m[j] - m[j - 2], d2 = m[j + 2] - m[j]; if (d1 * d2 < 0 && Math.abs(d1) + Math.abs(d2) > 0.06) ext++; }
      amp[nm].extrema = ext;
    }
    const I = area.I ?? (area.aVL != null && area.aVR != null ? area.aVL - area.aVR : 0);
    const F = area.aVF ?? (area.II != null && area.III != null ? (area.II + area.III) / 2 : 0);
    const axis = Math.atan2(F, I) * 180 / Math.PI;
    // P wave from lead II (or V1)
    let pr = null, pPresent = false, pAmp = 0;
    const pl = med.II || med.V1 || med.I;
    if (pl) {
      const m = pl.sig; const a = Math.max(0, on - Math.round(Math.min(0.42, 0.55 * rrMed / 1000) * fs)), b = on - Math.round(0.03 * fs);
      let best = 0, ib = -1; for (let j = a; j < b; j++) if (Math.abs(m[j]) > best) { best = Math.abs(m[j]); ib = j; }
      // noise: std of segment
      let s2 = 0, c = 0; for (let j = 0; j < Math.max(4, a); j++) { s2 += m[j] * m[j]; c++; } const noise = Math.sqrt(s2 / Math.max(c, 1));
      const qrsAmp = Math.max(...names.map(k => Math.max(Math.abs(amp[k].R), Math.abs(amp[k].S))));
      if (ib > 0 && best > 0.05 && best > 2.5 * noise && rrCV < 0.15 && !(rrMed < 460 && qrs >= 120) && best < 0.6 * qrsAmp) {
        pPresent = true; pAmp = m[ib];
        // P onset ~ half a P-wave duration before the P peak (peak position is the robust fiducial)
        pr = (on - ib) / fs * 1000 + 80;
      }
    }
    // T end (tangent method) on the lead with largest T after QRS
    let qt = null;
    {
      let bestLead = null, bt = 0, it = 0;
      for (const nm of names) { const m = med[nm].sig; for (let j = off + Math.round(0.06 * fs); j < n - 2; j++) if (Math.abs(m[j]) > bt) { bt = Math.abs(m[j]); bestLead = nm; it = j; } }
      if (bestLead) {
        const m = med[bestLead].sig; let sl = 0, js = it;
        for (let j = it; j < n - 2; j++) { const d = (m[j + 1] - m[j - 1]) / 2; if (Math.abs(d) > Math.abs(sl) && Math.sign(d) === -Math.sign(m[it])) { sl = d; js = j; } }
        if (sl) { const tend = js - m[js] / sl; if (tend > off && tend < n) qt = (tend - on) / fs * 1000; }
      }
    }
    const qtc = qt ? qt / Math.sqrt(rrMed / 1000) : null;
    const tPol = {}; for (const nm of names) { const m = med[nm].sig; let s = 0; for (let j = off + Math.round(0.05 * fs); j < Math.min(n, off + Math.round(0.3 * fs)); j++) s += m[j]; tPol[nm] = s; }
    return { ok: true, hr, rr, rrMed, rrCV, beatTimes, med, pre, post, fs, on, off, qrs, area, amp, axis, pr, pPresent, pAmp, qt, qtc, tPol, nBeats: beatTimes.length };
  }

  const api = { digitize, measure, LAYOUTS, LEADS, detectBeats };
  if (typeof module !== 'undefined') module.exports = api; else root.ECGDigitizer = api;
})(this);
