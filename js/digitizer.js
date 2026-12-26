// 12-lead ECG paper/PDF/photo digitiser: page rectification and lighting correction, grid calibration,
// trace extraction, layout segmentation, multi-lead beat detection, beat-by-beat P-wave detection with
// QRS-T cancellation, atrial flutter/fibrillation analysis, median beats and fiducial measurements.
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

  // ======================================================================= image preparation
  // Small "ink" map: max colour channel (black ink is dark in every channel, coloured grid ink is not)
  function smallMap(img, maxDim) {
    const { width: W, height: H, data } = img;
    const s = Math.min(1, maxDim / Math.max(W, H)); const w = Math.max(8, Math.round(W * s)), h = Math.max(8, Math.round(H * s));
    const m = new Float32Array(w * h), c = new Float32Array(w * h);
    for (let y = 0; y < H; y++) {
      const row = Math.min(h - 1, (y * s) | 0) * w;
      for (let x = 0, p = y * W * 4; x < W; x++, p += 4) {
        const i = row + Math.min(w - 1, (x * s) | 0); const r = data[p], g = data[p + 1], b = data[p + 2];
        m[i] += r > g ? (r > b ? r : b) : (g > b ? g : b); c[i]++;
      }
    }
    for (let i = 0; i < m.length; i++) m[i] /= c[i] || 1;
    return { m, w, h, s };
  }
  function boxBlur(a, w, h, r) {
    const t = new Float32Array(a.length), o = new Float32Array(a.length);
    for (let y = 0; y < h; y++) { let s = 0, n = 0; for (let x = -r; x < w + r; x++) { if (x + r < w) { s += a[y * w + x + r]; n++; } if (x - r - 1 >= 0) { s -= a[y * w + x - r - 1]; n--; } if (x >= 0 && x < w) t[y * w + x] = s / n; } }
    for (let x = 0; x < w; x++) { let s = 0, n = 0; for (let y = -r; y < h + r; y++) { if (y + r < h) { s += t[(y + r) * w + x]; n++; } if (y - r - 1 >= 0) { s -= t[(y - r - 1) * w + x]; n--; } if (y >= 0 && y < h) o[y * w + x] = s / n; } }
    return o;
  }
  function otsu(vals, lo, hi) {
    const hist = new Float64Array(256); let tot = 0, sum = 0;
    for (const v of vals) { const k = Math.max(0, Math.min(255, v | 0)); if (k < lo || k > hi) continue; hist[k]++; }
    for (let k = 0; k < 256; k++) { tot += hist[k]; sum += k * hist[k]; }
    let wB = 0, sB = 0, best = -1, thr = (lo + hi) / 2;
    for (let t = 0; t < 256; t++) { wB += hist[t]; if (!wB) continue; const wF = tot - wB; if (!wF) break; sB += t * hist[t]; const mB = sB / wB, mF = (sum - sB) / wF, v = wB * wF * (mB - mF) ** 2; if (v > best) { best = v; thr = t; } }
    return thr;
  }
  // page outline in a photo: bright, connected, largest region; returns 4 corners (small-map coords) or null
  function findPage(S) {
    const { w, h } = S; const b = boxBlur(S.m, w, h, Math.max(2, Math.round(Math.max(w, h) / 120)));
    const thr = otsu(b, 0, 255);
    const mask = new Uint8Array(w * h); for (let i = 0; i < mask.length; i++) mask[i] = b[i] > thr ? 1 : 0;
    // largest 4-connected bright component
    const lab = new Int32Array(w * h).fill(-1); let bestL = -1, bestN = 0; const q = new Int32Array(w * h);
    for (let i0 = 0, L = 0; i0 < mask.length; i0++) {
      if (!mask[i0] || lab[i0] >= 0) continue; let qh = 0, qt = 0; q[qt++] = i0; lab[i0] = L; let n = 0;
      while (qh < qt) { const i = q[qh++]; n++; const x = i % w, y = (i / w) | 0; for (const j of [x > 0 ? i - 1 : -1, x < w - 1 ? i + 1 : -1, y > 0 ? i - w : -1, y < h - 1 ? i + w : -1]) if (j >= 0 && mask[j] && lab[j] < 0) { lab[j] = L; q[qt++] = j; } }
      if (n > bestN) { bestN = n; bestL = L; } L++;
    }
    if (bestN < 0.25 * w * h) return null;
    // fill holes (traces, shadows inside the page): flood the outside from the border
    const out = new Uint8Array(w * h); let qt = 0, qh = 0;
    const push = i => { if (!out[i] && lab[i] !== bestL) { out[i] = 1; q[qt++] = i; } };
    for (let x = 0; x < w; x++) { push(x); push((h - 1) * w + x); } for (let y = 0; y < h; y++) { push(y * w); push(y * w + w - 1); }
    while (qh < qt) { const i = q[qh++]; const x = i % w, y = (i / w) | 0; if (x > 0) push(i - 1); if (x < w - 1) push(i + 1); if (y > 0) push(i - w); if (y < h - 1) push(i + w); }
    const page = i => !out[i];
    // edge touching: if the page covers (almost) every border, there is nothing to rectify
    const edgeFrac = [0, 0, 0, 0]; for (let x = 0; x < w; x++) { edgeFrac[0] += page(x); edgeFrac[2] += page((h - 1) * w + x); } for (let y = 0; y < h; y++) { edgeFrac[3] += page(y * w); edgeFrac[1] += page(y * w + w - 1); }
    edgeFrac[0] /= w; edgeFrac[2] /= w; edgeFrac[1] /= h; edgeFrac[3] /= h;
    if (edgeFrac.every(f => f > 0.9)) return null;
    // boundary samples per side, then robust line fits
    const top = [], bot = [], left = [], right = [];
    for (let x = Math.round(w * 0.08); x < w * 0.92; x += 2) { let y = 0; while (y < h && !page(y * w + x)) y++; if (y < h) top.push([x, y]); y = h - 1; while (y >= 0 && !page(y * w + x)) y--; if (y >= 0) bot.push([x, y]); }
    for (let y = Math.round(h * 0.08); y < h * 0.92; y += 2) { let x = 0; while (x < w && !page(y * w + x)) x++; if (x < w) left.push([x, y]); x = w - 1; while (x >= 0 && !page(y * w + x)) x--; if (x >= 0) right.push([x, y]); }
    const fit = (pts, horiz) => { // y = a x + b (horiz) or x = a y + b
      let P = pts.map(p => horiz ? p : [p[1], p[0]]);
      for (let it = 0; it < 3; it++) {
        const n = P.length; if (n < 6) return null; let sx = 0, sy = 0, sxx = 0, sxy = 0; for (const [x, y] of P) { sx += x; sy += y; sxx += x * x; sxy += x * y; }
        const a = (n * sxy - sx * sy) / (n * sxx - sx * sx || 1), b0 = (sy - a * sx) / n;
        const res = P.map(([x, y]) => Math.abs(y - a * x - b0)); const mad = medianOf(res) || 0.5;
        const keep = P.filter((p, i) => res[i] <= 2.5 * mad + 0.5); if (keep.length === P.length || it === 2) return { a, b: b0, horiz };
        P = keep;
      }
    };
    // a side whose boundary runs along the image border is the frame, not the page edge: do not trust the quad
    const onBorder = (pts, f) => pts.length && medianOf(pts.map(f)) < 0.015 * Math.max(w, h);
    if (onBorder(top, p => p[1]) || onBorder(bot, p => h - 1 - p[1]) || onBorder(left, p => p[0]) || onBorder(right, p => w - 1 - p[0])) return null;
    const L = [fit(top, true), fit(right, false), fit(bot, true), fit(left, false)]; if (L.some(l => !l)) return null;
    const inter = (hl, vl) => { // y = a1 x + b1 ; x = a2 y + b2
      const y = (hl.a * vl.b + hl.b) / (1 - hl.a * vl.a); return [vl.a * y + vl.b, y];
    };
    const C = [inter(L[0], L[3]), inter(L[0], L[1]), inter(L[2], L[1]), inter(L[2], L[3])]; // TL TR BR BL
    if (C.some(([x, y]) => !isFinite(x) || x < -0.1 * w || x > 1.1 * w || y < -0.1 * h || y > 1.1 * h)) return null;
    const area = Math.abs((C[0][0] * C[1][1] - C[1][0] * C[0][1]) + (C[1][0] * C[2][1] - C[2][0] * C[1][1]) + (C[2][0] * C[3][1] - C[3][0] * C[2][1]) + (C[3][0] * C[0][1] - C[0][0] * C[3][1])) / 2;
    if (area < 0.3 * w * h) return null;
    // what lies outside the page must look like background (desk/table: little fine texture). Printed grid outside
    // means the "page" is only the brighter part of a creased or shaded sheet; then do not crop.
    { const hf = new Float64Array(2), cnt = new Float64Array(2); const fine = boxBlur(S.m, w, h, 1);
      const inside = (x, y) => { // point-in-convex-quad test
        let sgn = 0; for (let k = 0; k < 4; k++) { const [ax, ay] = C[k], [bx, by] = C[(k + 1) % 4]; const c = (bx - ax) * (y - ay) - (by - ay) * (x - ax); const sg = c > 0 ? 1 : -1; if (!sgn) sgn = sg; else if (sg !== sgn) return false; } return true; };
      for (let y = 2; y < h - 2; y += 2) for (let x = 2; x < w - 2; x += 2) { const i = y * w + x; const k = inside(x, y) ? 0 : 1; hf[k] += Math.abs(S.m[i] - fine[i]); cnt[k]++; }
      if (cnt[1] < 0.02 * (cnt[0] + cnt[1])) return null; // hardly anything outside: nothing to rectify
      if (hf[1] / cnt[1] > 0.45 * hf[0] / (cnt[0] || 1)) return null; }
    return C;
  }
  function homography(src, dst) { // maps src[i] -> dst[i], 4 points
    const A = [], bv = [];
    for (let i = 0; i < 4; i++) { const [x, y] = src[i], [u, v] = dst[i]; A.push([x, y, 1, 0, 0, 0, -u * x, -u * y]); bv.push(u); A.push([0, 0, 0, x, y, 1, -v * x, -v * y]); bv.push(v); }
    for (let c = 0; c < 8; c++) { // gaussian elimination
      let p = c; for (let r = c + 1; r < 8; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r;
      [A[c], A[p]] = [A[p], A[c]]; [bv[c], bv[p]] = [bv[p], bv[c]];
      for (let r = 0; r < 8; r++) if (r !== c) { const f = A[r][c] / A[c][c]; for (let k = c; k < 8; k++) A[r][k] -= f * A[c][k]; bv[r] -= f * bv[c]; }
    }
    const h = bv.map((v, i) => v / A[i][i]); return [h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], 1];
  }
  // rotation that best aligns grid lines and traces with the image rows (max projection energy)
  function skewAngle(S) {
    const { m, w, h } = S; const pts = [];
    let mx = 0; for (const v of m) if (v > mx) mx = v;
    const bl = boxBlur(m, w, h, 6);
    // thin dark lines on paper only: skip margins and large dark areas (scan wedges, desk, shadows) whose edges
    // would dominate the projection
    const big = boxBlur(m, w, h, 12); let pm = 0; for (const v of big) pm = Math.max(pm, v);
    const mx0 = Math.round(w * 0.06), my0 = Math.round(h * 0.06);
    for (let y = my0; y < h - my0; y += 1) for (let x = mx0; x < w - mx0; x += 1) { const i = y * w + x; if (big[i] < 0.6 * pm) continue; const d = bl[i] - m[i]; if (d > 6) pts.push(x - w / 2, y - h / 2, Math.min(d, 60)); }
    if (pts.length < 300) return 0;
    const nb = h * 2 + 8, prof = new Float64Array(nb);
    const score = a => { const c = Math.cos(a), s = Math.sin(a); prof.fill(0); for (let k = 0; k < pts.length; k += 3) { const yy = (-pts[k] * s + pts[k + 1] * c + nb / 2) | 0; if (yy >= 0 && yy < nb) prof[yy] += pts[k + 2]; } let e = 0; for (const v of prof) e += v * v; return e; };
    let best = 0, bs = -1; for (let a = -8; a <= 8; a += 0.5) { const sc = score(a * Math.PI / 180); if (sc > bs) { bs = sc; best = a; } }
    let b2 = best; for (let a = best - 0.5; a <= best + 0.5; a += 0.1) { const sc = score(a * Math.PI / 180); if (sc > bs) { bs = sc; b2 = a; } }
    return b2 * Math.PI / 180;
  }
  function warp(img, oW, oH, map) { // map(u,v) -> [x,y] in source
    const { width: W, height: H, data } = img; const out = new Uint8ClampedArray(oW * oH * 4);
    for (let v = 0; v < oH; v++) for (let u = 0; u < oW; u++) {
      const [x, y] = map(u, v); const o = (v * oW + u) * 4;
      if (!(x >= 0 && y >= 0 && x < W - 1 && y < H - 1)) { out[o] = out[o + 1] = out[o + 2] = 255; out[o + 3] = 0; continue; } // alpha 0 = outside the photo
      const x0 = x | 0, y0 = y | 0, fx = x - x0, fy = y - y0, p = (y0 * W + x0) * 4, q = p + W * 4;
      for (let c = 0; c < 3; c++) out[o + c] = (data[p + c] * (1 - fx) + data[p + 4 + c] * fx) * (1 - fy) + (data[q + c] * (1 - fx) + data[q + 4 + c] * fx) * fy;
      out[o + 3] = data[p + 3] && data[q + 4 + 3] ? 255 : 0;
    }
    return { width: oW, height: oH, data: out };
  }
  // evens out shading, shadows and colour cast: each channel divided by its local paper level
  function flatten(img) {
    const { width: W, height: H, data } = img; const B = Math.max(16, Math.round(Math.max(W, H) / 48));
    const bw = Math.ceil(W / B), bh = Math.ceil(H / B); const out = new Uint8ClampedArray(data.length);
    for (let c = 0; c < 3; c++) {
      const mx = new Float32Array(bw * bh);
      // 95th percentile of each block (robust paper level, ignores ink and single bright specks)
      const hist = new Uint16Array(256);
      for (let by = 0; by < bh; by++) for (let bx = 0; bx < bw; bx++) {
        hist.fill(0); let n = 0;
        for (let y = by * B; y < Math.min(H, by * B + B); y += 2) for (let x = bx * B; x < Math.min(W, bx * B + B); x += 2) { const q = (y * W + x) * 4; if (!data[q + 3]) continue; hist[data[q + c]]++; n++; }
        let k = 255, acc = 0; const lim = n * 0.05; while (k > 0 && acc + hist[k] <= lim) { acc += hist[k]; k--; }
        mx[by * bw + bx] = n > 8 ? k : 0; // 0 = no photo pixels; filled from neighbours below
      }
      // blocks with no paper showing (dense ink, page edge) read far darker than their neighbourhood: replace them
      // by the neighbourhood median, then smooth lightly so the estimate follows shading without spilling over
      const d = Float32Array.from(mx);
      for (let it = 0; it < 2; it++) for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++) {
        const nb = []; for (let j = -2; j <= 2; j++) for (let i = -2; i <= 2; i++) { const yy = y + j, xx = x + i; if ((i || j) && yy >= 0 && yy < bh && xx >= 0 && xx < bw) nb.push(d[yy * bw + xx]); }
        nb.sort((a, b) => a - b); const md = nb[nb.length >> 1]; if (d[y * bw + x] < 0.8 * md) d[y * bw + x] = md;
      }
      const sm = boxBlur(d, bw, bh, 1);
      // bilinear upsampling with precomputed column tables; one interpolated block row per image row
      const X0 = new Int32Array(W), X1 = new Int32Array(W), FX = new Float32Array(W), rowBg = new Float32Array(bw);
      for (let x = 0; x < W; x++) { const gx = Math.max(0, Math.min(bw - 1.001, (x + 0.5) / B - 0.5)); X0[x] = gx | 0; FX[x] = gx - X0[x]; X1[x] = Math.min(bw - 1, X0[x] + 1); }
      for (let y = 0; y < H; y++) {
        const gy = Math.max(0, Math.min(bh - 1.001, (y + 0.5) / B - 0.5)), y0 = gy | 0, fy = gy - y0, y1 = Math.min(bh - 1, y0 + 1);
        for (let i = 0; i < bw; i++) rowBg[i] = sm[y0 * bw + i] * (1 - fy) + sm[y1 * bw + i] * fy;
        for (let x = 0, p = y * W * 4 + c; x < W; x++, p += 4) {
          const bg = rowBg[X0[x]] * (1 - FX[x]) + rowBg[X1[x]] * FX[x];
          out[p] = data[p - c + 3] ? data[p] * 255 / (bg > 40 ? bg : 40) : 255;
        }
      }
    }
    for (let p = 3; p < out.length; p += 4) out[p] = 255;
    return { width: W, height: H, data: out };
  }
  function prepare(img, opt) {
    opt = opt || {}; const info = { page: null, angle: 0, flattened: false };
    let cur = img;
    if (!opt.noRectify) {
      const S = smallMap(img, 640);
      const C = opt.noPage ? null : findPage(S);
      const W = img.width, H = img.height, s = S.s;
      const nearCorners = C && [[0, 0], [S.w, 0], [S.w, S.h], [0, S.h]].every((p, i) => Math.hypot(C[i][0] - p[0], C[i][1] - p[1]) < 0.015 * Math.max(S.w, S.h));
      let map = null, oW = W, oH = H;
      if (C && !nearCorners) {
        const F = C.map(([x, y]) => [x / s, y / s]);
        const wTop = Math.hypot(F[1][0] - F[0][0], F[1][1] - F[0][1]), wBot = Math.hypot(F[2][0] - F[3][0], F[2][1] - F[3][1]);
        const hL = Math.hypot(F[3][0] - F[0][0], F[3][1] - F[0][1]), hR = Math.hypot(F[2][0] - F[1][0], F[2][1] - F[1][1]);
        let ow = (wTop + wBot) / 2, oh = (hL + hR) / 2; const k = Math.min(1, 2400 / ow); ow = Math.round(ow * k); oh = Math.round(oh * k);
        const Hm = homography([[0, 0], [ow, 0], [ow, oh], [0, oh]], F);
        map = (u, v) => { const z = Hm[6] * u + Hm[7] * v + 1; return [(Hm[0] * u + Hm[1] * v + Hm[2]) / z, (Hm[3] * u + Hm[4] * v + Hm[5]) / z]; };
        oW = ow; oH = oh; info.page = F;
        cur = warp(img, oW, oH, map);
      }
      const a = skewAngle(smallMap(cur, 900));
      if (Math.abs(a) > 0.12 * Math.PI / 180) {
        const c = Math.cos(a), sn = Math.sin(a), cx = cur.width / 2, cy = cur.height / 2; const base = cur;
        cur = warp(base, base.width, base.height, (u, v) => [c * (u - cx) - sn * (v - cy) + cx, sn * (u - cx) + c * (v - cy) + cy]);
        info.angle = a * 180 / Math.PI;
      }
    }
    if (!opt.noFlatten) { cur = flatten(cur); info.flattened = true; }
    return { img: cur, info };
  }

  // ======================================================================= masks & grid
  // running max over a window of 2r+1 (van Herk / Gil-Werman), rows then columns, flat typed-array loops
  function maxFilter(src, W, H, r) {
    const n = W * H, tmp = new Uint8Array(n), out = new Uint8Array(n), k = 2 * r + 1, L = Math.max(W, H) + 2 * r;
    const buf = new Uint8Array(L + k), g = new Uint8Array(L + k), h = new Uint8Array(L + k);
    const run = len => { // buf[0..len+2r) padded -> result in g/h; value i = max(h[i], g[i+2r])
      const m = len + 2 * r;
      for (let i = 0; i < m; i++) g[i] = (i % k === 0) ? buf[i] : (buf[i] > g[i - 1] ? buf[i] : g[i - 1]);
      for (let i = m - 1; i >= 0; i--) h[i] = (i % k === k - 1 || i === m - 1) ? buf[i] : (buf[i] > h[i + 1] ? buf[i] : h[i + 1]);
    };
    for (let y = 0; y < H; y++) { const o = y * W; buf.fill(0); for (let x = 0; x < W; x++) buf[x + r] = src[o + x]; run(W); for (let x = 0; x < W; x++) { const a = h[x], c = g[x + 2 * r]; tmp[o + x] = a > c ? a : c; } }
    for (let x = 0; x < W; x++) { buf.fill(0); for (let y = 0, o = x; y < H; y++, o += W) buf[y + r] = tmp[o]; run(H); for (let y = 0, o = x; y < H; y++, o += W) { const a = h[y], c = g[y + 2 * r]; out[o] = a > c ? a : c; } }
    return out;
  }
  function masks(img) {
    const { width: W, height: Hh, data } = img;
    const n = W * Hh;
    const V = new Uint8Array(n), sat = new Uint8Array(n);
    const hist = new Uint32Array(256);
    for (let i = 0, p = 0; i < n; i++, p += 4) {
      const r = data[p], g = data[p + 1], b = data[p + 2];
      const mx = Math.max(r, g, b), mn = Math.min(r, g, b); V[i] = mx; sat[i] = mx - mn; hist[mx]++;
    }
    let paper = 255, best = 0; for (let l = 128; l < 256; l++) if (hist[l] > best) { best = hist[l]; paper = l; }
    // ink = thin dark strokes: darkness relative to the paper level within ~1 mm (smooth shading, folds and
    // shadows are dark too but not locally), split from grid lines and noise by Otsu on that contrast
    const r = Math.max(3, Math.min(9, Math.round(Math.max(W, Hh) / 330)));
    const bg = maxFilter(V, W, Hh, r);
    const D = new Uint8Array(n), dh = new Uint32Array(256);
    for (let i = 0; i < n; i++) { const d = bg[i] > V[i] ? Math.round((bg[i] - V[i]) * 255 / Math.max(60, bg[i])) : 0; D[i] = d; dh[d]++; }
    // three classes (paper texture / grid lines / ink): two-threshold Otsu, ink = the darkest class
    const P0 = new Float64Array(257), S0 = new Float64Array(257);
    for (let l = 0; l < 256; l++) { const c = l >= 12 ? dh[l] : 0; P0[l + 1] = P0[l] + c; S0[l + 1] = S0[l] + l * c; }
    const cls = (a, b) => { const w = P0[b] - P0[a]; return w > 0 ? (S0[b] - S0[a]) ** 2 / w : 0; };
    const otsu3 = hi => { let bv = -1, ta = 40, tb = 90; for (let a = 13; a < hi - 6; a++) for (let b = a + 4; b < hi - 1; b++) { const v = cls(12, a) + cls(a, b) + cls(b, hi); if (v > bv) { bv = v; ta = a; tb = b; } } return [ta, tb]; };
    // share of pixels at or above a contrast level in the central part of the image (where the traces are)
    const cHist = new Uint32Array(256); let cN = 0;
    for (let y = Math.round(Hh * 0.2); y < Hh * 0.8; y += 2) for (let x = Math.round(W * 0.2); x < W * 0.8; x += 2) { cHist[D[y * W + x]]++; cN++; }
    const cFrac = t => { let c = 0; for (let l = t; l < 256; l++) c += cHist[l]; return c / (cN || 1); };
    let [t1, thrD] = otsu3(256);
    // the darkest class is ink only if traces can be in it; otherwise it holds page edges, wedges or shadows:
    // split again below it
    for (let it = 0; it < 2 && cFrac(thrD) < 0.004; it++) { const hi = thrD; [t1, thrD] = otsu3(hi); }
    if (cFrac(thrD) < 0.004) thrD = t1;
    thrD = Math.max(40, Math.min(170, thrD));
    const thr = thrD;
    const trace = new Uint8Array(n), grid = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      if (D[i] >= thrD && sat[i] < 110) trace[i] = 1;
      else if (sat[i] > 40 || D[i] > 18) grid[i] = 1;
    }
    // hysteresis: faint parts of a stroke (steep QRS limbs, JPEG-softened trace) join the ink when they touch it
    // (only on dense dark grids, where the trace contrast is low)
    if (cFrac(t1) > 0.08) { const lo = Math.round((t1 + thrD) / 2); const q = new Int32Array(n); let qt = 0;
      for (let i = 0; i < n; i++) if (trace[i]) q[qt++] = i;
      for (let qh = 0; qh < qt; qh++) { const i = q[qh], x = i % W;
        for (let dy = -W; dy <= W; dy += W) for (let dx = -1; dx <= 1; dx++) { const j = i + dy + dx; if (j < 0 || j >= n || (dx < 0 && x === 0) || (dx > 0 && x === W - 1)) continue;
          if (!trace[j] && D[j] >= lo && sat[j] < 110) { trace[j] = 1; grid[j] = 0; q[qt++] = j; } } } }
    // dark printed grid lines: within each tile, a pixel row (column) that is mostly ink is a grid line. Its pixels
    // are cleared unless ink continues above/below (left/right), i.e. a trace crosses it there.
    { const TW = Math.max(60, Math.round(W / 7)), TH = Math.max(60, Math.round(Hh / 6)); const kill = new Uint8Array(n);
      const gRow = new Uint8Array(n), gCol = new Uint8Array(n);
      for (let tx = 0; tx < W; tx += TW) { const x1 = Math.min(W, tx + TW), w = x1 - tx;
        for (let y = 0; y < Hh; y++) { let c = 0; const r = y * W; for (let x = tx; x < x1; x++) c += trace[r + x]; if (c > 0.5 * w) for (let x = tx; x < x1; x++) gRow[r + x] = 1; } }
      for (let ty = 0; ty < Hh; ty += TH) { const y1 = Math.min(Hh, ty + TH), h = y1 - ty;
        for (let x = 0; x < W; x++) { let c = 0; for (let y = ty; y < y1; y++) c += trace[y * W + x]; if (c > 0.5 * h) for (let y = ty; y < y1; y++) gCol[y * W + x] = 1; } }
      const inkOff = (i, flag) => trace[i] && !flag[i];
      for (let y = 1; y < Hh - 1; y++) for (let x = 1; x < W - 1; x++) {
        const i = y * W + x; if (!trace[i]) continue;
        if (gRow[i] && !(inkOff(i - W, gRow) || inkOff(i + W, gRow) || inkOff(i - W - 1, gRow) || inkOff(i - W + 1, gRow) || inkOff(i + W - 1, gRow) || inkOff(i + W + 1, gRow))) kill[i] = 1;
        if (gCol[i] && !(inkOff(i - 1, gCol) || inkOff(i + 1, gCol) || inkOff(i - 1 - W, gCol) || inkOff(i - 1 + W, gCol) || inkOff(i + 1 - W, gCol) || inkOff(i + 1 + W, gCol))) kill[i] = 1;
      }
      for (let i = 0; i < n; i++) if (kill[i]) trace[i] = 0; }
    // specks: grid fragments and noise form small isolated blobs; traces and print are long connected strokes
    { const lab = new Int32Array(n).fill(0), q = new Int32Array(n), lim = Math.max(6, Math.round(Math.max(W, Hh) / 110));
      for (let i0 = 0; i0 < n; i0++) {
        if (!trace[i0] || lab[i0]) continue; let qh = 0, qt = 0; q[qt++] = i0; lab[i0] = 1; let x0 = W, x1 = 0, y0 = Hh, y1 = 0;
        while (qh < qt) { const i = q[qh++], x = i % W, y = (i / W) | 0; if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
          for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) { const xx = x + dx, yy = y + dy; if (xx < 0 || yy < 0 || xx >= W || yy >= Hh) continue; const j = yy * W + xx; if (trace[j] && !lab[j]) { lab[j] = 1; q[qt++] = j; } } }
        if (x1 - x0 < lim && y1 - y0 < lim) for (let k = 0; k < qt; k++) trace[q[k]] = 0;
      } }
    // page frames, table rules and scan edges: long straight ink lines are not ECG traces
    const vMax = Math.round(Hh * 0.3), hMax = Math.round(W * 0.45);
    for (let x = 0; x < W; x++) { let y = 0; while (y < Hh) { if (!trace[y * W + x]) { y++; continue; } let e = y; while (e < Hh && (trace[e * W + x] || (e + 1 < Hh && trace[(e + 1) * W + x]))) e++; if (e - y > vMax) for (let q = y; q < e; q++) trace[q * W + x] = 0; y = e + 1; } }
    for (let y = 0; y < Hh; y++) { let x = 0; const r = y * W; while (x < W) { if (!trace[r + x]) { x++; continue; } let e = x; while (e < W && (trace[r + e] || (e + 1 < W && trace[r + e + 1]))) e++; if (e - x > hMax) for (let q = x; q < e; q++) trace[r + q] = 0; x = e + 1; } }
    return { W, H: Hh, trace, grid, thr, paper, D, t1 };
  }

  function period(profile, minP, maxP) {
    const n = profile.length; let mean = 0; for (const v of profile) mean += v; mean /= n;
    const x = profile.map(v => v - mean);
    const ac = []; let a0 = 0; for (let i = 0; i < n; i++) a0 += x[i] * x[i];
    for (let lag = 0; lag <= maxP * 6 && lag < n / 2; lag++) { let s = 0; for (let i = 0; i + lag < n; i++) s += x[i] * x[i + lag]; ac.push(s / (a0 || 1)); }
    let bestP = 0, bestS = -1;
    for (let p = minP; p <= maxP && p < ac.length - 1; p++) {
      if (!(ac[p] > ac[p - 1] && ac[p] >= ac[p + 1])) continue;
      let sc = ac[p]; let k = 2, cnt = 1; while (k * p < ac.length && k <= 5) { sc += ac[Math.round(k * p)] || 0; k++; cnt++; }
      sc /= cnt; if (sc > bestS) { bestS = sc; bestP = p; }
    }
    if (bestP > 0 && bestP + 1 < ac.length) { const y0 = ac[bestP - 1], y1 = ac[bestP], y2 = ac[bestP + 1]; const d = (y0 - y2) / (2 * (y0 - 2 * y1 + y2) || 1); bestP += Math.max(-0.5, Math.min(0.5, d)); }
    // precision: locate the autocorrelation peak near m periods (m = 5, 10, 20) and divide by m
    if (bestP > 0) {
      const acAt = L => { let s = 0; for (let i = 0; i + L < n; i++) s += x[i] * x[i + L]; return s / (a0 || 1); };
      for (const mlt of [5, 10, 20]) {
        const c = Math.round(bestP * mlt); if (c + bestP >= n * 0.6) break;
        let bl = -1, bv = -Infinity; const r = Math.max(1, Math.round(bestP * 0.5));
        const vals = {}; for (let L = c - r; L <= c + r; L++) { vals[L] = acAt(L); if (vals[L] > bv) { bv = vals[L]; bl = L; } }
        if (bl <= c - r || bl >= c + r || bv < 0.15) break;
        const y0 = vals[bl - 1], y1 = vals[bl], y2 = vals[bl + 1]; const d = (y0 - y2) / (2 * (y0 - 2 * y1 + y2) || 1);
        const pr = (bl + Math.max(-0.5, Math.min(0.5, d))) / mlt; if (Math.abs(pr / bestP - 1) < 0.08) bestP = pr; else break;
      }
    }
    return { p: bestP, score: bestS };
  }

  function gridScale(M) {
    const { W, H, grid } = M;
    // central region only: page edges, desk and margins add non-periodic structure
    const xa = Math.round(W * 0.15), xb = Math.round(W * 0.85), ya = Math.round(H * 0.15), yb = Math.round(H * 0.85);
    const col = new Float64Array(xb - xa), row = new Float64Array(yb - ya);
    for (let y = ya; y < yb; y++) for (let x = xa; x < xb; x++) if (grid[y * W + x]) { col[x - xa]++; row[y - ya]++; }
    const a = period(Array.from(col), 3, Math.max(8, W / 60)), b = period(Array.from(row), 3, Math.max(8, H / 40));
    let p = (a.p && b.p) ? (a.score >= b.score ? a.p : b.p) : (a.p || b.p);
    if (a.p && b.p && Math.abs(a.p - b.p) / Math.max(a.p, b.p) < 0.12) p = (a.p + b.p) / 2;
    return { pxPerMm: p, score: Math.max(a.score, b.score), cand: [a, b] };
  }

  function smooth(arr, w) { const o = new Float64Array(arr.length); let s = 0; const q = []; for (let i = 0; i < arr.length; i++) { s += arr[i]; q.push(arr[i]); if (q.length > w) s -= q.shift(); o[i - (w >> 1) >= 0 ? i - (w >> 1) : 0] = s / q.length; } return o; }

  function findRows(M, pxPerMm) {
    const { W, H, trace } = M;
    const prof = new Float64Array(H);
    let x0 = W, x1 = 0;
    // x extent from columns that carry trace in many rows (ignores stray specks near the edges)
    const colCount = new Uint32Array(W);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (trace[y * W + x]) { prof[y]++; colCount[x]++; }
    const cMax = Math.max(1, ...colCount); for (let x = 0; x < W; x++) if (colCount[x] > cMax * 0.04) { if (x < x0) x0 = x; if (x > x1) x1 = x; }
    if (x1 <= x0) { x0 = 0; x1 = W - 1; }
    const sm = smooth(prof, Math.max(3, Math.round(pxPerMm * 3)));
    const minSep = pxPerMm * 18;
    let mx = 0; for (const v of sm) if (v > mx) mx = v;
    const peaks = [];
    for (let y = 1; y < H - 1; y++) if (sm[y] >= sm[y - 1] && sm[y] > sm[y + 1] && sm[y] > mx * 0.18) peaks.push(y);
    peaks.sort((a, b) => sm[b] - sm[a]);
    const sel = [];
    for (const p of peaks) if (sel.every(q => Math.abs(q - p) > minSep)) sel.push(p);
    sel.sort((a, b) => a - b);
    let best = null;
    const norm = mx || 1;
    for (let R = 3; R <= 6; R++) {
      for (let d = 22 * pxPerMm; d <= 62 * pxPerMm; d += Math.max(1, pxPerMm * 0.5)) {
        for (let y0 = 8 * pxPerMm; y0 + (R - 1) * d < H - 6 * pxPerMm; y0 += Math.max(1, pxPerMm * 0.5)) {
          let sc = 0, mn = 1e9;
          for (let k = 0; k < R; k++) { const y = Math.round(y0 + k * d); let v = 0; for (let q = -2; q <= 2; q++) v = Math.max(v, sm[Math.min(H - 1, Math.max(0, y + q * Math.round(pxPerMm)))]); v /= norm; sc += v; mn = Math.min(mn, v); }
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
            const flat = dir => { let c = 0; const L = Math.round(3.5 * pxPerMm); for (let k = 1; k <= L; k++) { const xx = x + dir * k; if (xx < 0 || xx >= W) break; if (trace[y * W + xx] || trace[(y + 1) * W + xx] || (y > 0 && trace[(y - 1) * W + xx])) c++; } return c / L; };
            if (flat(1) > 0.85 || flat(-1) > 0.85) found.push({ x, top: y, bot: e - 1, len });
          }
          y = e;
        }
      }
    }
    found.sort((a, b) => a.bot - b.bot);
    const cl = [];
    for (const f of found) { const c = cl.find(c => Math.abs(c.bot - f.bot) < 3 * pxPerMm); if (c) { c.n++; c.len.push(f.len); c.bots.push(f.bot); } else cl.push({ bot: f.bot, n: 1, len: [f.len], bots: [f.bot] }); }
    return cl.filter(c => c.n >= 2).map(c => ({ y: medianOf(c.bots), len: medianOf(c.len) }));
  }

  function findTicks(M, pxPerMm, x0, x1) {
    const { W, H, trace } = M; const found = [];
    for (const f of [0.25, 0.5, 0.75]) {
      const xb = Math.round(x0 + (x1 - x0) * f);
      for (let x = xb - Math.round(2.5 * pxPerMm); x <= xb + Math.round(2.5 * pxPerMm); x++) {
        if (x < 3 || x >= W - 3) continue;
        let y = 0;
        while (y < H) {
          if (!trace[y * W + x]) { y++; continue; }
          let e = y; while (e < H && trace[e * W + x]) e++;
          const len = e - y;
          if (len >= 2.5 * pxPerMm && len <= 9 * pxPerMm) {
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

  // y(x) polyline of one row. The search band reaches into the neighbouring rows (tall QRS complexes overlap
  // them); continuity with the previous column keeps the tracker on its own lead.
  function traceBand(M, yTop, yBot, x0, x1, yStart, yHome) {
    const { W, trace } = M; const nX = x1 - x0 + 1; const out = new Float64Array(nX).fill(NaN);
    const band = yBot - yTop;
    // ink runs per column
    const R = new Array(nX);
    for (let x = x0; x <= x1; x++) {
      const runs = []; let inRun = false, rs = 0;
      for (let y = yTop; y <= yBot; y++) { const v = trace[y * W + x]; if (v && !inRun) { inRun = true; rs = y; } else if (!v && inRun) { inRun = false; runs.push([rs, y - 1]); } }
      if (inRun) runs.push([rs, yBot]);
      R[x - x0] = runs.length > 12 ? runs.sort((p, q) => Math.abs((p[0] + p[1]) / 2 - yHome) - Math.abs((q[0] + q[1]) / 2 - yHome)).slice(0, 12) : runs;
    }
    // Viterbi over non-empty columns: cost = jump between runs (relaxed across gaps) + pull toward the row baseline
    const lam = 1.2 / Math.max(20, band * 0.25);
    const cols = []; for (let i = 0; i < nX; i++) if (R[i].length) cols.push(i);
    if (!cols.length) return null;
    const cost = [], back = [];
    const home = r => { const c = (r[0] + r[1]) / 2; return lam * Math.max(0, Math.abs(c - yHome) - 0.1 * band) * Math.abs(c - yHome) / 10; };
    const gapD = (p, q) => q[0] > p[1] ? q[0] - p[1] : (p[0] > q[1] ? p[0] - q[1] : 0);
    cost.push(R[cols[0]].map(r => gapD([yStart, yStart], r) * 0.5 + home(r))); back.push(R[cols[0]].map(() => -1));
    for (let k = 1; k < cols.length; k++) {
      const gap = cols[k] - cols[k - 1]; const rel = 1 / (1 + 0.15 * (gap - 1));
      const P = R[cols[k - 1]], C = R[cols[k]], pc = cost[k - 1];
      const ck = new Float64Array(C.length), bk = new Int16Array(C.length);
      for (let j = 0; j < C.length; j++) {
        let best = Infinity, bi = 0;
        for (let i = 0; i < P.length; i++) { const d = gapD(P[i], C[j]); const v = pc[i] + d * rel + (d > 0.35 * band ? 4 * d : 0); if (v < best) { best = v; bi = i; } }
        ck[j] = best + home(C[j]) + 0.15 * gap; bk[j] = bi;
      }
      cost.push(ck); back.push(bk);
    }
    let j = 0; { const lc = cost[cost.length - 1]; for (let i = 1; i < lc.length; i++) if (lc[i] < lc[j]) j = i; }
    const sel = new Array(cols.length);
    for (let k = cols.length - 1; k >= 0; k--) { sel[k] = R[cols[k]][j]; j = back[k][j]; }
    // y within a long (steep) run: its far end is a real peak only if a neighbouring column's run reaches the same
    // end; a stroke from another lead merely passing through the baseline is collapsed to the end near the trace
    let prev = yStart;
    for (let k = 0; k < cols.length; k++) {
      const r = sel[k]; let y;
      if (r[1] - r[0] > 3) {
        const farTop = Math.abs(r[0] - prev) > Math.abs(r[1] - prev); const far = farTop ? r[0] : r[1], near = farTop ? r[1] : r[0];
        const reach = q => q && (farTop ? q[0] <= far + 2 : q[1] >= far - 2);
        const nb = (k + 1 < cols.length && cols[k + 1] - cols[k] <= 3 ? sel[k + 1] : null), pb = (k > 0 && cols[k] - cols[k - 1] <= 3 ? sel[k - 1] : null);
        y = reach(nb) || reach(pb) ? far : near;
      } else y = (r[0] + r[1]) / 2;
      out[cols[k]] = y; prev = y;
    }
    let last = -1;
    for (let i = 0; i < out.length; i++) {
      if (!isNaN(out[i])) { if (last >= 0 && i - last > 1) for (let k = last + 1; k < i; k++) out[k] = out[last] + (out[i] - out[last]) * (k - last) / (i - last); last = i; }
    }
    const first = out.findIndex(v => !isNaN(v)); if (first < 0) return null;
    for (let i = 0; i < first; i++) out[i] = out[first];
    for (let i = last + 1; i < out.length; i++) out[i] = out[last];
    return out;
  }
  function traceBandGreedy(M, yTop, yBot, x0, x1, yStart) {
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

  // fraction of a traced path that runs over blank paper (teleports between strokes, gap interpolation)
  function offInk(M, tr, x0) {
    const { W, H, trace } = M; let off = 0, tot = 0;
    for (let i = 1; i < tr.length; i++) {
      const x = x0 + i; const a = Math.round(Math.min(tr[i - 1], tr[i])), b = Math.round(Math.max(tr[i - 1], tr[i]));
      for (let y = Math.max(0, a - 1); y <= Math.min(H - 1, b + 1); y++) { tot++; const p = y * W + x; if (!trace[p] && !trace[p - 1] && !(x + 1 < W && trace[p + 1])) off++; }
    }
    return tot ? off / tot : 1;
  }
  function medianOf(a) { const b = Array.from(a).filter(v => isFinite(v)).sort((x, y) => x - y); return b.length ? b[b.length >> 1] : 0; }
  function pct(a, q) { const b = Array.from(a).filter(v => isFinite(v)).sort((x, y) => x - y); return b.length ? b[Math.min(b.length - 1, Math.floor(q * b.length))] : 0; }

  function resample(arr, srcRate, dstRate) {
    const n = Math.floor(arr.length * dstRate / srcRate); const o = new Float64Array(n);
    for (let i = 0; i < n; i++) { const x = i * srcRate / dstRate; const k = Math.floor(x), f = x - k; o[i] = (arr[k] ?? arr[arr.length - 1]) * (1 - f) + (arr[k + 1] ?? arr[arr.length - 1]) * f; }
    return o;
  }

  function detrend(sig, fs) {
    const w = Math.round(0.6 * fs); const n = sig.length; const base = new Float64Array(n);
    const step = Math.max(1, Math.round(fs * 0.05));
    const knots = [];
    for (let c = 0; c < n; c += step) { const a = Math.max(0, c - w / 2), b = Math.min(n, c + w / 2); knots.push([c, medianOf(sig.subarray(a, b))]); }
    for (let i = 0, k = 0; i < n; i++) { while (k + 1 < knots.length && knots[k + 1][0] <= i) k++; const [c0, v0] = knots[k], [c1, v1] = knots[Math.min(k + 1, knots.length - 1)]; base[i] = c1 === c0 ? v0 : v0 + (v1 - v0) * (i - c0) / (c1 - c0); }
    const o = new Float64Array(n); for (let i = 0; i < n; i++) o[i] = sig[i] - base[i];
    return o;
  }

  // merge the learned mask with the contrast mask: keep contrast ink the network agrees with (near a predicted stroke),
  // and add faint pixels the network is sure about that are at least somewhat darker than the local paper
  function combineNet(M, net, pxPerMm, mode) {
    const { W, H, trace, D } = M, n = W * H, out = new Uint8Array(n);
    if (mode === 'N') return net;
    const r = Math.max(1, Math.round(pxPerMm * 0.25)), near = new Uint8Array(n), tmp = new Uint8Array(n);
    for (let y = 0; y < H; y++) { const o = y * W; let last = -1e9; for (let x = 0; x < W; x++) { if (net[o + x]) last = x; if (x - last <= r) tmp[o + x] = 1; } last = 1e9; for (let x = W - 1; x >= 0; x--) { if (net[o + x]) last = x; if (last - x <= r) tmp[o + x] = 1; } }
    for (let x = 0; x < W; x++) { let last = -1e9; for (let y = 0; y < H; y++) { if (tmp[y * W + x]) last = y; if (y - last <= r) near[y * W + x] = 1; } last = 1e9; for (let y = H - 1; y >= 0; y--) { if (tmp[y * W + x]) last = y; if (last - y <= r) near[y * W + x] = 1; } }
    const lo = Math.max(14, Math.round(M.t1 * 0.8));
    for (let i = 0; i < n; i++) out[i] = (trace[i] && near[i]) || (mode === 'B' && net[i] && D[i] >= lo) ? 1 : 0;
    return out;
  }

  function digitize(input, opt) {
    opt = opt || {};
    const prep = opt.prepared ? { img: input, info: {} } : prepare(input, opt);
    const img = prep.img;
    const M = masks(img);
    const gs = gridScale(M);
    const fr = findRows(M, gs.pxPerMm || 8);
    const span = fr.x1 - fr.x0, pxFromSpan = span / 252;
    let pxPerMm = opt.pxPerMm || 0, calNote = 'manual';
    if (!pxPerMm) {
      const cands = [];
      for (const c of gs.cand) if (c.p) for (const div of [1, 2, 5]) cands.push({ p: c.p / div, s: c.score });
      let best = null;
      for (const c of cands) { const mm = span / c.p; if (mm > 200 && mm < 300 && c.p >= 2.5) { const err = Math.abs(mm - 250); if (!best || err < best.err) best = { p: c.p, err }; } }
      if (best) { pxPerMm = best.p; calNote = 'grid'; } else { pxPerMm = pxFromSpan; calNote = 'trace-span'; }
    }
    // optional learned trace mask (TraceNet): replaces the contrast-threshold ink mask once the scale is known
    let traceSource = 'contrast';
    if (typeof opt.traceMask === 'function') {
      try { const tm = opt.traceMask(img, pxPerMm); if (tm && tm.length === M.W * M.H) { M.trace = combineNet(M, tm, pxPerMm, opt.netMode || 'B'); traceSource = 'net'; } } catch (e) { traceSource = 'contrast (net failed)'; }
    }
    let rowsInfo = findRows(M, pxPerMm);
    let pulses = findPulses(M, pxPerMm, fr.x0, fr.x1);
    // a faint grid can give the wrong spacing. A 12-lead printout is 10 s wide (250 mm at 25 mm/s) and its calibration pulse
    // 10 mm tall, so when the grid's scale puts the strip far from 250 mm and the pulses agree with 250 mm, the pulses win
    if (calNote === 'grid' && pulses.length >= 3) { const pl = medianOf(pulses.map(p => p.len)) / 10, mmG = span / pxPerMm;
      if (Math.abs(mmG - 250) > 18 && pl > 2.5 && Math.abs(pl * 250 / span - 1) < 0.08) { pxPerMm = pl; calNote = 'pulse (grid disagreed)'; rowsInfo = findRows(M, pxPerMm); pulses = findPulses(M, pxPerMm, fr.x0, fr.x1); } }
    // no usable grid period: a standard 1-mV calibration pulse is 10 mm tall
    if (calNote === 'trace-span' && pulses.length >= 3) { const pl = medianOf(pulses.map(p => p.len)) / 10; if (pl > 2.5 && Math.abs(pl * 250 / span - 1) < 0.35) { pxPerMm = pl; calNote = 'pulse'; rowsInfo = findRows(M, pxPerMm); pulses = findPulses(M, pxPerMm, fr.x0, fr.x1); } }
    const ticks = findTicks(M, pxPerMm, fr.x0, fr.x1);
    // calibration pulses mark row baselines exactly; separator ticks only refine profile rows (noise makes
    // spurious ticks, so they never add rows on their own)
    // a real pulse sits on a row baseline: the trace-density profile is high there
    { let pm = 0; for (const v of rowsInfo.prof) pm = Math.max(pm, v); const ok = y => { let v = 0; for (let q = Math.round(y - 3 * pxPerMm); q <= y + 3 * pxPerMm; q++) if (q >= 0 && q < M.H) v = Math.max(v, rowsInfo.prof[q]); return v >= 0.3 * pm; };
      for (let i = pulses.length - 1; i >= 0; i--) if (!ok(pulses[i].y)) pulses.splice(i, 1);
      // all calibration pulses on a page have the same height
      if (pulses.length >= 3) { const ml = medianOf(pulses.map(p => p.len)); for (let i = pulses.length - 1; i >= 0; i--) if (Math.abs(pulses[i].len - ml) > 0.15 * ml) pulses.splice(i, 1); } }
    let cue = pulses.map(p => p.y).filter(y => y > 0 && y < M.H);
    if (pulses.length < 3) {
      rowsInfo.rows = rowsInfo.rows.map(y => { const t = ticks.filter(t => Math.abs(t.y - y) < 4 * pxPerMm).sort((a, b) => Math.abs(a.y - y) - Math.abs(b.y - y))[0]; return t ? t.y : y; });
      cue = [];
    }
    cue.sort((a, b) => a - b);
    for (let i = cue.length - 1; i > 0; i--) if (cue[i] - cue[i - 1] < 12 * pxPerMm) cue.splice(i, 1); // duplicate cues
    if (!opt.rows && cue.length >= 3) {
      const gaps = []; for (let i = 1; i < cue.length; i++) gaps.push(cue[i] - cue[i - 1]);
      const pitch = Math.min(...gaps.filter(g => g > 15 * pxPerMm).concat([medianOf(gaps)]));
      // a gap of ~2 pitches means a missed pulse: insert the row one pitch down, snapped to the trace density
      const snap = y => { let by = Math.round(y), bv = -1; for (let q = Math.round(y - 4 * pxPerMm); q <= y + 4 * pxPerMm; q++) if (q >= 0 && q < M.H && rowsInfo.prof[q] > bv) { bv = rowsInfo.prof[q]; by = q; } return by; };
      if (pitch >= 15 * pxPerMm) for (let i = 1, ins = 0; i < cue.length && ins < 6; i++) if (cue[i] - cue[i - 1] > 1.6 * pitch) { const y = snap(cue[i - 1] + pitch); if (y - cue[i - 1] > 0.6 * pitch && cue[i] - y > 0.6 * pitch) { cue.splice(i, 0, y); ins++; } }
      // profile rows below the last cue that no cue explains (rhythm strips printed without pulses) are added
      const lastCue = cue[cue.length - 1], firstCue = cue[0];
      for (const y of rowsInfo.rows) if (y > lastCue + 0.6 * pitch && y < M.H - 3 * pxPerMm && cue.every(c => Math.abs(c - y) > 0.6 * pitch)) cue.push(y);
      // one row above the first cue (its pulse was missed) if the trace density there is as high as on cued rows
      { const ya = snap(firstCue - pitch); let pm = 0; for (const c of cue) pm += rowsInfo.prof[Math.round(c)] || 0; pm /= cue.length;
        if (ya > 4 * pxPerMm && firstCue - ya > 0.75 * pitch && (rowsInfo.prof[ya] || 0) > 0.5 * pm && cue.length < 6) cue.push(ya); }
      cue.sort((a, b) => a - b);
      rowsInfo.rows = cue;
    }
    if (opt.rows) rowsInfo.rows = opt.rows.slice();
    const pulseMm = pulses.length >= 3 ? medianOf(pulses.map(p => p.len)) / pxPerMm : null;
    const layoutName = opt.layout || guessLayout(rowsInfo.rows.length);
    const layout = LAYOUTS[layoutName];
    const speed = opt.speed || 25, gain = opt.gainMm || (pulseMm && pulseMm > 4 && pulseMm < 22 ? (Math.abs(pulseMm - 10) < 1.5 ? 10 : Math.abs(pulseMm - 5) < 1 ? 5 : Math.abs(pulseMm - 20) < 2 ? 20 : 10) : 10);
    const fs = 500;
    let pxX = pxPerMm; if (calNote === 'grid' && prep.info.page) { const ax = gs.cand[0]; if (ax && ax.p) for (const div of [1, 2, 5]) { const q = ax.p / div; if (Math.abs(q / pxPerMm - 1) < 0.08) { pxX = q; break; } } }
    let rows = rowsInfo.rows.slice(0, layout.rows.length);
    while (rows.length < layout.rows.length) rows.push(rows.length ? Math.min(M.H - 1, rows[rows.length - 1] + 30 * pxPerMm) : M.H / 2);
    const segs = {}; const debug = { rows, bands: [], cols: [], traces: [] };
    // common time origin: the latest trace start across rows after the calibration pulse (rows are simultaneous)
    const RW = [];
    for (let r = 0; r < layout.rows.length; r++) {
      const y = rows[r];
      const pitchUp = r ? y - rows[r - 1] : 36 * pxPerMm, pitchDn = r < rows.length - 1 ? rows[r + 1] - y : 36 * pxPerMm;
      // tracking band reaches 85 % of the way to the neighbouring baselines; the x-extent is taken from the core band
      const yTop = Math.max(0, Math.round(y - 0.85 * pitchUp)), yBot = Math.min(M.H - 1, Math.round(y + 0.85 * pitchDn));
      const cTop = Math.max(0, Math.round(y - 0.45 * pitchUp)), cBot = Math.min(M.H - 1, Math.round(y + 0.45 * pitchDn));
      let xs = M.W, xe = 0;
      const colHits = new Uint16Array(M.W);
      for (let yy = cTop; yy <= cBot; yy++) for (let x = 0; x < M.W; x++) if (M.trace[yy * M.W + x]) colHits[x]++;
      for (let x = 0; x < M.W; x++) if (colHits[x]) { if (x < xs) xs = x; if (x > xe) xe = x; }
      if (fr.x1 > fr.x0) { xs = Math.max(xs, fr.x0 - Math.round(2 * pxPerMm)); xe = Math.min(xe, fr.x1 + Math.round(2 * pxPerMm)); }
      if (xe - xs < 20 * pxPerMm) continue;
      const trV = traceBand(M, yTop, yBot, xs, xe, y, y);
      const trG = traceBandGreedy(M, Math.max(0, Math.round(y - 0.6 * pitchUp)), Math.min(M.H - 1, Math.round(y + 0.6 * pitchDn)), xs, xe, y);
      const cV = trV ? offInk(M, trV, xs) : 9, cG = trG ? offInk(M, trG, xs) : 9;
      const tr = cG < cV ? trG : trV; // keep whichever path stays on the ink
      if (!tr) continue;
      // calibration pulse: a plateau >= 6 mm above the baseline lasting 1.5-8 mm within the first/last 30 mm
      const cut = (fromStart) => {
        const lim = Math.min(tr.length, Math.round(30 * pxPerMm)); let run = 0, end = 0, lo = 0, hi = 0;
        for (let k = 0; k < lim; k++) {
          const i = fromStart ? k : tr.length - 1 - k;
          // the pulse top is flat (within ~1 mm); a tall QRS complex at the edge of the strip is not
          if (y - tr[i] > 6 * pxPerMm) { if (!run) { lo = hi = tr[i]; } run++; lo = Math.min(lo, tr[i]); hi = Math.max(hi, tr[i]); }
          else { if (run >= 1.5 * pxPerMm && run <= 8 * pxPerMm && hi - lo <= 1.2 * pxPerMm) end = k; run = 0; if (end) break; }
        }
        return end ? end + Math.round(1.5 * pxPerMm) : 0;
      };
      const c0 = cut(true), c1 = cut(false);
      RW.push({ r, y, yTop, yBot, pitchUp, pitchDn, tr, xs, xe, xa: xs + c0, xb: xe - c1 });
    }
    // rows are printed on one time axis: a row whose calibration pulse was missed (or whose trace ends early) must not
    // carry its own time origin, or its leads drift against the others (a 10 mm offset is 400 ms at 25 mm/s).
    // Common start = latest row start, common end = earliest row end, when the rows differ by less than 15 mm.
    if (RW.length > 1) {
      const tol = 15 * pxPerMm, xas = RW.map(q => q.xa), xbs = RW.map(q => q.xb);
      const XA = Math.max(...xas), XB = Math.min(...xbs);
      for (const q of RW) { if (XA - q.xa < tol && XA >= q.xs) q.xa = XA; if (q.xb - XB < tol && XB <= q.xe) q.xb = XB; }
    }
    for (const q of RW) {
      const { r, y, yTop, yBot, pitchUp, pitchDn, tr, xs } = q;
      // rows of a standard printout span 10 s (250 mm at 25 mm/s); edge junk must not stretch the lead windows
      const xa = q.xa; let xb = q.xb; const span10 = 10 * speed * pxPerMm; if (xb - xa > span10 * 1.02 && xb - xa < span10 * 1.25) xb = Math.round(xa + span10);
      const names = layout.rows[r];
      const nc = names.length;
      // time base from the horizontal grid period (a rectified photo can be slightly anisotropic)
      let pxPerSec = pxX * speed;
      // after perspective rectification the page aspect can be a few % off; standard rows hold 10 s, so the row's own
      // span is the better time base there
      if (prep.info.page && !opt.pxPerMm) { const secs = (xb - xa) / pxPerSec; if (secs > 8.5 && secs < 11.5) pxPerSec = (xb - xa) / 10; }
      const totalSec = (xb - xa) / pxPerSec;
      debug.bands.push([yTop, yBot]);
      for (let c = 0; c < nc; c++) {
        const ca = Math.round(xa + (xb - xa) * c / nc), cb = Math.round(xa + (xb - xa) * (c + 1) / nc);
        const skip = Math.round(pxPerMm * 1.6);
        const a = ca + (c ? skip : 0) - xs, b = cb - (c < nc - 1 ? skip : 0) - xs;
        const part = tr.subarray(Math.max(0, a), Math.min(tr.length, b));
        const mv = new Float64Array(part.length);
        for (let i = 0; i < part.length; i++) mv[i] = (y - part[i]) / pxPerMm / gain;
        const src = pxPerSec;
        let sig = resample(mv, src, fs);
        sig = detrend(sig, fs);
        { const k = [1, 2, 3, 2, 1], o = new Float64Array(sig.length); for (let i = 0; i < sig.length; i++) { let a = 0, w = 0; for (let j = -2; j <= 2; j++) { const q = i + j; if (q >= 0 && q < sig.length) { a += sig[q] * k[j + 2]; w += k[j + 2]; } } o[i] = a / w; } sig = o; }
        const nm = names[c];
        const t0 = (ca - xa + (c ? skip : 0)) / pxPerSec;
        const key = nm.replace('*', '');
        const entry = { name: key, rhythm: nm.endsWith('*'), sig, t0, fs, rect: [ca, yTop, cb, yBot], row: r, xa, pxPerSec };
        if (nm.endsWith('*')) (segs.rhythm = segs.rhythm || []).push(entry); else segs[key] = entry;
        debug.cols.push([ca, cb, Math.round(y - 0.5 * pitchUp), Math.round(y + 0.5 * pitchDn), nm, xa, r, pxPerSec]);
      }
      debug.traces.push({ x0: xs, y: Array.from(tr), r });
      if (totalSec) debug.totalSec = totalSec;
    }
    return { M: { W: M.W, H: M.H, thr: M.thr, paper: M.paper }, img, prep: prep.info, traceSource, pxPerMm, calNote, grid: gs, layout: layoutName, segs, fs, debug, pulses, ticks, gainMm: gain, speed, rows };
  }

  // ======================================================================= beats
  function allSegs(D) { const out = []; for (const nm of LEADS) if (D.segs[nm]) out.push(D.segs[nm]); for (const s of D.segs.rhythm || []) out.push(s); return out; }
  function slopeEnergy(sig) {
    const n = sig.length, e = new Float64Array(n);
    for (let i = 2; i < n - 2; i++) { const d = (2 * sig[i + 1] + sig[i + 2] - sig[i - 2] - 2 * sig[i - 1]) / 8; e[i] = d * d; }
    return e;
  }
  function movAvg(a, w) { const n = a.length, o = new Float64Array(n); let s = 0; const h = w >> 1; for (let i = -h; i < n + h; i++) { if (i + h < n) s += a[i + h]; if (i - h - 1 >= 0) s -= a[i - h - 1]; if (i >= 0 && i < n) o[i] = s / (Math.min(n - 1, i + h) - Math.max(0, i - h) + 1); } return o; }

  // QRS detection on the common timeline from the slope energy of every lead window and rhythm strip
  function detectQRS(D) {
    const fs = D.fs; const segs = allSegs(D); if (!segs.length) return null;
    let T = 0; for (const s of segs) T = Math.max(T, s.t0 + s.sig.length / fs);
    const N = Math.ceil(T * fs) + 1; const E = new Float64Array(N), C = new Float64Array(N);
    for (const s of segs) {
      const e = slopeEnergy(s.sig); const edge = Math.round((s.rhythm ? 0.03 : 0.07) * fs); // lead-change tick marks sit at window edges
      for (let i = 0; i < edge && i < e.length; i++) { e[i] = 0; e[e.length - 1 - i] = 0; }
      const sc = pct(e, 0.97) || 1; const w = s.rhythm ? 2 : 1; const o = Math.round(s.t0 * fs);
      // the blanked window edges carry no information: leave them out of the average, or a column boundary shared by
      // every row dilutes the energy of a beat that falls on it
      for (let i = edge; i < e.length - edge; i++) { const j = o + i; if (j < 0 || j >= N) continue; E[j] += w * Math.min(4, e[i] / sc); C[j] += w; }
    }
    for (let i = 0; i < N; i++) E[i] = C[i] ? E[i] / C[i] : 0;
    const F = movAvg(E, Math.round(0.08 * fs));
    const refr = Math.round(0.22 * fs);
    const cand = []; for (let i = 1; i < N - 1; i++) if (F[i] >= F[i - 1] && F[i] > F[i + 1]) cand.push(i);
    const top = cand.map(i => F[i]).sort((a, b) => b - a); const ref = top.length ? top[Math.min(top.length - 1, Math.max(2, Math.floor(T / 1.5)))] : 1;
    const pick = (lst, thr) => { const out = []; for (const c of lst.slice().sort((a, b) => F[b] - F[a])) if (F[c] > thr && out.every(t => Math.abs(t - c) > refr)) out.push(c); return out.sort((a, b) => a - b); };
    let peaks = pick(cand, 0.3 * ref);
    // T-wave rejection: a small peak shortly after a beat
    peaks = peaks.filter((p, k) => !(k && p - peaks[k - 1] < 0.36 * fs && F[p] < 0.45 * F[peaks[k - 1]]));
    // search back in long gaps with a lower threshold
    for (let it = 0; it < 2 && peaks.length > 2; it++) {
      const rr = []; for (let k = 1; k < peaks.length; k++) rr.push(peaks[k] - peaks[k - 1]); const mr = medianOf(rr);
      const add = [];
      for (let k = 1; k < peaks.length; k++) if (peaks[k] - peaks[k - 1] > 1.6 * mr) {
        const inside = cand.filter(c => c > peaks[k - 1] + refr && c < peaks[k] - refr);
        const g = pick(inside, 0.15 * ref); if (g.length) add.push(g.sort((a, b) => F[b] - F[a])[0]);
      }
      if (!add.length) break; peaks = peaks.concat(add).sort((a, b) => a - b);
    }
    // centre = max slope energy near the integrated peak; onset/offset where the energy falls to 6 %
    const floor = 3 * medianOf(E);
    const beats = peaks.map(p => {
      let c = p, bv = -1; for (let k = Math.max(0, p - Math.round(0.06 * fs)); k <= Math.min(N - 1, p + Math.round(0.06 * fs)); k++) if (E[k] > bv) { bv = E[k]; c = k; }
      const th = Math.max(0.06 * bv, floor), hold = Math.round(0.01 * fs);
      let on = c; while (on > Math.max(0, c - 0.12 * fs) && !E.slice(Math.max(0, on - hold), on).every(v => v < th)) on--;
      let off = c; while (off < Math.min(N - 1, c + 0.16 * fs) && !E.slice(off, off + hold).every(v => v < th)) off++;
      return { c, on, off, e: bv };
    });
    return { beats, E, F, N, fs, T };
  }

  // ======================================================================= atrial activity
  // QRS-T cancellation in one lead window: median QRS-T template (aligned on beat centres) subtracted beat by beat.
  // full=false cancels only the QRS (for spectral flutter/fibrillation analysis).
  function cancel(seg, beats, fs, full, rrMed) {
    const sig = seg.sig, n = sig.length, A = Float64Array.from(sig);
    const o = Math.round(seg.t0 * fs);
    const pre = Math.round(0.07 * fs), post = full ? Math.round(Math.min(0.46, Math.max(0.26, 0.62 * rrMed / 1000)) * fs) : Math.round(0.1 * fs);
    const L = pre + post + 1, q0 = pre - Math.round(0.04 * fs), q1 = pre + Math.round(0.06 * fs);
    const blank = [];
    const blankRange = (a, b) => { a = Math.max(0, a); b = Math.min(n - 1, b); if (b <= a) return; const ya = A[a], yb = A[b]; for (let t = a; t <= b; t++) { A[t] = ya + (yb - ya) * (t - a) / (b - a); blank.push(t); } };
    const inside = k => k - pre >= 0 && k + post < n;
    const build = ks => { const T = new Float64Array(L), col = []; for (let j = 0; j < L; j++) { col.length = 0; for (const k of ks) col.push(sig[k - pre + j]); col.sort((x, y) => x - y); T[j] = col[col.length >> 1]; } return T; };
    // correlation of template and signal on the QRS core at a lag; best lag within +-14 ms
    const corrAt = (T, k) => { let sxy = 0, sxx = 0, syy = 0, sx = 0, sy = 0, c = 0; for (let j = q0; j <= q1; j++) { const t = k - pre + j; if (t < 0 || t >= n) continue; const x = T[j], y = sig[t]; sx += x; sy += y; sxx += x * x; syy += y * y; sxy += x * y; c++; } if (c < 6) return -1; return (sxy - sx * sy / c) / Math.sqrt((sxx - sx * sx / c) * (syy - sy * sy / c) || 1); };
    const align = (T, k) => { let bl = 0, br = -2; const LG = Math.round(0.014 * fs); for (let lag = -LG; lag <= LG; lag++) { const r = corrAt(T, k + lag); if (r > br) { br = r; bl = lag; } } return { k: k + bl, r: br }; };
    let ks = beats.map(b => b.c - o).filter(inside);
    if (ks.length < 2) { for (const b of beats) { const k = b.c - o; blankRange(k - pre, k + Math.round(0.08 * fs)); } return { A, blank, ok: false }; }
    let tmpl = build(ks);
    // two passes: align every beat to the template, rebuild it from the well-matching (dominant) beats
    for (let it = 0; it < 2; it++) { const al = ks.map(k => align(tmpl, k)); const good = al.filter(a => a.r > 0.8 && inside(a.k)).map(a => a.k); if (good.length >= 2) tmpl = build(good); }
    const taper = j => { const r1 = Math.round(0.025 * fs), r2 = Math.round(0.05 * fs); if (j < r1) return 0.5 - 0.5 * Math.cos(Math.PI * j / r1); if (j > L - 1 - r2) return 0.5 - 0.5 * Math.cos(Math.PI * (L - 1 - j) / r2); return 1; };
    const fit = (k, j0, j1) => { let sx = 0, sy = 0, sxx = 0, sxy = 0, c = 0; for (let j = j0; j <= j1; j++) { const t = k - pre + j; if (t < 0 || t >= n) continue; const x = tmpl[j], y = sig[t]; sx += x; sy += y; sxx += x * x; sxy += x * y; c++; } if (c < 6) return { g: 1, off: 0 }; const vx = sxx - sx * sx / c, cxy = sxy - sx * sy / c; const g = vx > 1e-9 ? cxy / vx : 1; return { g, off: (sy - g * sx) / c }; };
    const tStart = pre + Math.round(0.12 * fs); let nIn = 0, nGood = 0;
    for (const b of beats) {
      const a0 = align(tmpl, b.c - o); const k = a0.k; if (k + post < 0 || k - pre >= n) continue;
      if (inside(k)) { nIn++; if (a0.r >= 0.85) nGood++; }
      if (a0.r < 0.8) { blankRange(k - pre, k + Math.round((full ? 0.32 : 0.1) * fs)); continue; } // ectopic / aberrant: no template
      const f1 = fit(k, q0, q1); const g1 = Math.max(0.6, Math.min(1.5, f1.g));
      // repolarisation gain fitted separately (T amplitude changes with cycle length), kept close to the QRS gain
      let g2 = g1; if (full && L - 1 > tStart + 20) { const f2 = fit(k, tStart, L - 1); g2 = Math.max(g1 * 0.75, Math.min(g1 * 1.3, f2.g)); }
      for (let j = 0; j < L; j++) { const t = k - pre + j; if (t < 0 || t >= n) continue; const w = j < tStart - 10 ? 0 : j > tStart + 10 ? 1 : (j - tStart + 10) / 20; const g = g1 * (1 - w) + g2 * w; A[t] -= taper(j) * (g * tmpl[j] + f1.off); }
      for (let j = pre - Math.round(0.03 * fs); j <= pre + Math.round(0.05 * fs); j++) { const t = k - pre + j; if (t >= 0 && t < n) blank.push(t); }
    }
    return { A, blank, ok: true, tmpl, pre, post, consist: nIn ? nGood / nIn : null };
  }
  function bandpass(x, fs, lo, hi) { // moving-average band-pass: remove slow drift, smooth fast noise
    const a = movAvg(x, Math.max(3, Math.round(fs / lo))); const h = new Float64Array(x.length); for (let i = 0; i < x.length; i++) h[i] = x[i] - a[i];
    return movAvg(h, Math.max(1, Math.round(fs / hi / 2)) | 1);
  }
  // matched filter: sliding correlation coefficient and amplitude of a P template
  function matched(A, tp, fs) {
    const n = A.length, L = tp.length, h = L >> 1; const rho = new Float64Array(n), amp = new Float64Array(n);
    let tm = 0, tMax = -Infinity, tMin = Infinity; for (const v of tp) { tm += v; if (v > tMax) tMax = v; if (v < tMin) tMin = v; } tm /= L; let tv = 0; const t0 = tp.map(v => v - tm); for (const v of t0) tv += v * v; tv = Math.sqrt(tv) || 1;
    for (let i = h; i < n - h; i++) { let m = 0; for (let j = 0; j < L; j++) m += A[i - h + j]; m /= L; let sxy = 0, syy = 0; for (let j = 0; j < L; j++) { const y = A[i - h + j] - m; sxy += t0[j] * y; syy += y * y; } rho[i] = sxy / (tv * Math.sqrt(syy) || 1); amp[i] = sxy / tv / tv * (tMax - tMin); }
    return { rho, amp };
  }
  // dominant atrial frequency and organisation of the QRS-cancelled residual (flutter vs fibrillation)
  function atrialSpectrum(Aq, fs, blank) {
    const dec = 5, fs2 = fs / dec; const x = []; const bl = new Uint8Array(Aq.length); for (const b of blank) bl[b] = 1;
    for (let i = 0; i + dec <= Aq.length; i += dec) { let s = 0, c = 0; for (let j = 0; j < dec; j++) if (!bl[i + j]) { s += Aq[i + j]; c++; } x.push(c ? s / c : NaN); }
    // fill blanked samples by linear interpolation
    let last = -1; for (let i = 0; i < x.length; i++) if (!isNaN(x[i])) { if (last >= 0) for (let k = last + 1; k < i; k++) x[k] = x[last] + (x[i] - x[last]) * (k - last) / (i - last); else for (let k = 0; k < i; k++) x[k] = x[i]; last = i; }
    for (let k = last + 1; k < x.length; k++) x[k] = last >= 0 ? x[last] : 0;
    const n = x.length; if (n < fs2 * 1.5) return null;
    const m = x.reduce((a, b) => a + b, 0) / n; const xs = x.map((v, i) => (v - m) * (0.5 - 0.5 * Math.cos(2 * Math.PI * i / (n - 1))));
    const df = 0.05, P = []; let tot = 0;
    for (let f = 2; f <= 12; f += df) { let re = 0, im = 0; for (let i = 0; i < n; i++) { const a = 2 * Math.PI * f * i / fs2; re += xs[i] * Math.cos(a); im -= xs[i] * Math.sin(a); } const p = re * re + im * im; P.push([f, p]); tot += p; }
    let fd = 0, pm = -1; for (const [f, p] of P) if (f >= 3 && f <= 10 && p > pm) { pm = p; fd = f; }
    const band = (f0, w) => P.filter(([f]) => Math.abs(f - f0) <= w).reduce((a, [, p]) => a + p, 0);
    const oi = (band(fd, 0.5) + band(2 * fd, 0.5)) / (tot || 1);
    let rms = 0; for (const v of xs) rms += v * v; rms = Math.sqrt(rms / n);
    // autocorrelation at atrial-flutter cycle lengths (140-320 ms): repeating atrial waves between the QRS complexes
    const xm = x.map(v => v - m); let a0 = 0; for (const v of xm) a0 += v * v; let ac = -1, acLag = 0;
    const acAt = L => { let s = 0; for (let i = 0; i + L < n; i++) s += xm[i] * xm[i + L]; return s / (a0 || 1) * n / (n - L); };
    for (let L = Math.round(0.14 * fs2); L <= Math.round(0.32 * fs2); L++) { const v = acAt(L); if (v > ac) { ac = v; acLag = L; } }
    const ac2 = acLag ? acAt(2 * acLag) : 0;
    return { fd, oi, rms, dur: n / fs2, ac, acLag: acLag / fs2, ac2 };
  }

  function atrialAnalysis(D, Q, rrMed, opt) {
    const fs = D.fs; const beats = Q.beats;
    const strips = (D.segs.rhythm || []).slice();
    const primary = strips.find(s => s.name === 'II') || strips[0] || D.segs.II || D.segs.V1;
    if (!primary) return null;
    // leads used for P detection: the rhythm strip plus the lead windows in which P waves are usually clearest
    const pLeads = [primary].concat(['II', 'III', 'aVF', 'V1', 'I', 'V2'].map(k => D.segs[k]).filter(s => s && s !== primary)).concat(strips.filter(s => s !== primary));
    const per = pLeads.map(seg => {
      const c = cancel(seg, beats, fs, true, rrMed);
      const A = bandpass(c.A, fs, 1.2, 18);
      const bl = new Uint8Array(A.length); for (const b of c.blank) bl[b] = 1;
      const quiet = []; for (let i = 0; i < A.length; i++) if (!bl[i]) quiet.push(Math.abs(A[i]));
      const noise = 1.4826 * medianOf(quiet) + 1e-4;
      return { seg, A, bl, noise, tmpl: c.tmpl, ok: c.ok, pre: c.pre, consist: c.consist };
    });
    const o0 = Math.round(primary.t0 * fs);
    // anchors: strongest deflection 90-450 ms before each QRS in the primary lead (polarity chosen by majority)
    const P0 = per[0]; const anc = { pos: [], neg: [] };
    for (let k = 0; k < beats.length; k++) {
      const b = beats[k]; const prevC = k ? beats[k - 1].c : b.c - Math.round(1.2 * fs);
      const a = Math.max(b.c - Math.round(0.45 * fs), prevC + Math.round(0.28 * fs), o0) - o0, e = b.on - Math.round(0.03 * fs) - o0;
      if (e - a < Math.round(0.05 * fs) || e >= P0.A.length) continue;
      let ip = -1, vp = 0, iN = -1, vn = 0; for (let j = Math.max(1, a); j < e; j++) { if (P0.bl[j]) continue; const v = P0.A[j]; if (v > vp) { vp = v; ip = j; } if (-v > vn) { vn = -v; iN = j; } }
      if (ip > 0) anc.pos.push([ip, vp]); if (iN > 0) anc.neg.push([iN, vn]);
    }
    const mp = medianOf(anc.pos.map(a => a[1])), mn = medianOf(anc.neg.map(a => a[1]));
    const pol = mp >= mn * 0.9 ? 1 : -1; const anchors = (pol > 0 ? anc.pos : anc.neg).filter(a => a[1] > 2.2 * P0.noise);
    const hw = Math.round(0.06 * fs);
    let tp = null;
    if (anchors.length >= 2) { tp = new Float64Array(2 * hw + 1); const col = []; for (let j = 0; j <= 2 * hw; j++) { col.length = 0; for (const [i] of anchors) { const t = i - hw + j; if (t >= 0 && t < P0.A.length) col.push(P0.A[t]); } tp[j] = medianOf(col); } }
    if (!tp || Math.max(...tp.map(Math.abs)) < 0.025) { tp = new Float64Array(2 * hw + 1); for (let j = 0; j <= 2 * hw; j++) tp[j] = pol * Math.exp(-0.5 * ((j - hw) / (0.022 * fs)) ** 2) * 0.1; }
    const tAmp = Math.max(...tp) - Math.min(...tp);
    // P onset offset from peak (template rises above 15 % of its peak)
    let onOff = Math.round(0.045 * fs); { const pk = tp.reduce((bi, v, i) => (pol * v > pol * tp[bi] ? i : bi), 0); let j = pk; while (j > 0 && pol * tp[j] > 0.15 * pol * tp[pk]) j--; onOff = Math.max(Math.round(0.025 * fs), Math.min(Math.round(0.07 * fs), pk - j)); }
    // matched filter in every P lead, each with its own polarity/template (same timing, so reuse the primary
    // anchor times shifted into the lead's window); scores are pooled on the common timeline
    const N = Q.N, score = new Float64Array(N), wsum = new Float64Array(N), ampP = new Float64Array(N);
    per.forEach((L, li) => {
      const o = Math.round(L.seg.t0 * fs); let t = tp;
      if (li) { // lead-specific template from anchor times that fall inside this window
        const col = []; const lt = new Float64Array(2 * hw + 1); let nA = 0;
        for (const [i] of anchors) { const g = i + o0 - o; if (g - hw >= 0 && g + hw < L.A.length) nA++; }
        if (nA >= 1) { for (let j = 0; j <= 2 * hw; j++) { col.length = 0; for (const [i] of anchors) { const g = i + o0 - o - hw + j; if (g >= 0 && g < L.A.length && i + o0 - o - hw >= 0 && i + o0 - o + hw < L.A.length) col.push(L.A[g]); } lt[j] = col.length ? medianOf(col) : 0; } if (Math.max(...lt) - Math.min(...lt) > 2.5 * L.noise) t = lt; else return; } else return;
      }
      const mf = matched(L.A, t, fs); const w = li ? 0.6 : 1.5; const ta = Math.max(...t) - Math.min(...t);
      for (let i = 0; i < L.A.length; i++) { const g = o + i; if (g < 0 || g >= N || L.bl[i]) continue; const snr = mf.amp[i] / (L.noise * 3); score[g] += w * mf.rho[i] * Math.min(1, Math.max(0, snr)); wsum[g] += w; if (!li) ampP[g] = mf.amp[i]; }
      L.tAmp = ta;
    });
    for (let i = 0; i < N; i++) score[i] = wsum[i] ? score[i] / wsum[i] : 0;
    // peaks of the pooled score; atrial refractory 180 ms
    const thr = opt.pThr != null ? opt.pThr : 0.42;
    const cand = []; for (let i = 1; i < N - 1; i++) if (score[i] > thr && score[i] >= score[i - 1] && score[i] > score[i + 1]) cand.push(i);
    cand.sort((a, b) => score[b] - score[a]);
    const ref = Math.round(0.18 * fs); const pk = [];
    for (const c of cand) if (pk.every(p => Math.abs(p - c) > ref)) pk.push(c);
    pk.sort((a, b) => a - b);
    // P waves at the conducted position (typical PR from the anchors) need ordinary evidence; any other P wave
    // (blocked, premature, dissociated) has to be clearer, because tracing noise produces P-like bumps
    const anchorPR = anchors.length ? medianOf(anchors.map(([i]) => { const g = i + o0; const b = beats.find(b => b.on > g); return b ? b.on - g : NaN; })) : NaN;
    const xThr = opt.pExtraThr != null ? opt.pExtraThr : 0.62, xAmp = opt.pExtraAmp != null ? opt.pExtraAmp : 0.6, aMin = opt.pAmpMin != null ? opt.pAmpMin : 0.4;
    let pBeats = pk.filter(i => {
      for (const b of beats) if (i > b.on - Math.round(0.02 * fs) && i < b.off + Math.round(0.02 * fs)) return false; // inside a QRS
      const a = ampP[i] === 0 ? tAmp : Math.abs(ampP[i]);
      if (a < aMin * tAmp) return false;
      const nb = beats.find(b => b.on > i); const conductedPos = nb && isFinite(anchorPR) && Math.abs((nb.on - i) - anchorPR) < 0.06 * fs;
      return conductedPos || (score[i] >= xThr && a >= xAmp * tAmp);
    }).map(i => ({ i, t: i / fs, score: score[i] }));
    // P waves hidden in a time-locked position (2:1 block, 2:1 flutter): look in the median QRS-T template of the
    // primary lead at half the cycle from the conducted P wave
    let hidden = null;
    if (P0.ok && P0.tmpl && pBeats.length && beats.length > 2) {
      const prs = []; for (const b of beats) { const p = pBeats.filter(p => p.i < b.on && b.on - p.i < 0.45 * fs).pop(); if (p) prs.push(b.c - p.i); }
      if (prs.length >= beats.length * 0.6) {
        const lag = medianOf(prs), rr = rrMed / 1000 * fs; const k = Math.round(P0.pre - lag + rr / 2); // template index of the hidden P
        if (k - hw > P0.pre + Math.round(0.1 * fs) && k + hw < P0.tmpl.length) {
          const seg = Array.from(P0.tmpl.slice(k - hw - 30, k + hw + 31)); // local polynomial detrend of the T wave
          const nn = seg.length, xsArr = seg.map((_, i) => i - nn / 2);
          let s0 = nn, s1 = 0, s2 = 0, s3 = 0, s4 = 0, y0 = 0, y1 = 0, y2 = 0; for (let i = 0; i < nn; i++) { const x = xsArr[i], y = seg[i]; s1 += x; s2 += x * x; s3 += x ** 3; s4 += x ** 4; y0 += y; y1 += x * y; y2 += x * x * y; }
          const det = s0 * (s2 * s4 - s3 * s3) - s1 * (s1 * s4 - s3 * s2) + s2 * (s1 * s3 - s2 * s2);
          if (Math.abs(det) > 1e-9) {
            const a0 = (y0 * (s2 * s4 - s3 * s3) - s1 * (y1 * s4 - s3 * y2) + s2 * (y1 * s3 - s2 * y2)) / det;
            const a1 = (s0 * (y1 * s4 - y2 * s3) - y0 * (s1 * s4 - s3 * s2) + s2 * (s1 * y2 - y1 * s2)) / det;
            const a2 = (s0 * (s2 * y2 - s3 * y1) - s1 * (s1 * y2 - s3 * y0) + y0 * (s1 * s3 - s2 * s2)) / det;
            const r = seg.map((y, i) => y - (a0 + a1 * xsArr[i] + a2 * xsArr[i] ** 2)).slice(30, 30 + 2 * hw + 1);
            let sxy = 0, sxx = 0, syy = 0; const tm = tp.reduce((a, b) => a + b, 0) / tp.length, rm = r.reduce((a, b) => a + b, 0) / r.length;
            for (let j = 0; j < r.length; j++) { sxy += (tp[j] - tm) * (r[j] - rm); sxx += (tp[j] - tm) ** 2; syy += (r[j] - rm) ** 2; }
            const rho = sxy / Math.sqrt(sxx * syy || 1), amp = Math.max(...r) - Math.min(...r);
            hidden = { rho, amp, rel: amp / (tAmp || 1) };
            // reported only: adding these P waves produced false 2:1 calls on sinus T waves in validation
            if (opt.addHiddenP && rho > 0.65 && amp > 0.45 * tAmp && amp > 3 * P0.noise) {
              const add = []; for (const b of beats) { const i = b.c - Math.round(lag) + Math.round(rr / 2); if (i > 0 && i < N && pBeats.every(p => Math.abs(p.i - i) > ref)) add.push({ i, t: i / fs, score: rho, hidden: true }); }
              pBeats = pBeats.concat(add).sort((a, b) => a.i - b.i); hidden.added = add.length;
            }
          }
        }
      }
    }
    // spectral flutter/fibrillation analysis on QRS-only cancelled residuals (primary strip + V1/II/aVF windows)
    const spec = [];
    for (const seg of [primary, D.segs.V1, D.segs.II, D.segs.aVF, D.segs.III].filter(Boolean)) {
      const c = cancel(seg, beats, fs, false, rrMed); const A = bandpass(c.A, fs, 2.5, 20);
      const s = atrialSpectrum(A, fs, c.blank); if (s) { s.lead = seg.name + (seg.rhythm ? '*' : ''); spec.push(s); }
    }
    const cs = per.map(L => L.consist).filter(v => v != null); const quality = cs.length ? medianOf(cs) : null;
    const out = { pBeats, pol, tp, tAmp, onOff, noise: P0.noise, hidden, spec, anchors: anchors.length, primaryLead: primary.name, quality };
    if (opt.debug) out.dbg = { score: Array.from(score), A: Array.from(P0.A), t0: primary.t0, lead: primary.name };
    return out;
  }

  // P-wave / AV relationship features from a list of P times (detected or edited by the user)
  function avFeatures(pTimes, beats, fs, onOff) {
    const P = pTimes.slice().sort((a, b) => a - b); const res = { nP: P.length };
    const pp = []; for (let i = 1; i < P.length; i++) pp.push((P[i] - P[i - 1]) * 1000);
    res.ppMed = pp.length ? medianOf(pp) : null; res.ppCV = pp.length > 2 ? Math.sqrt(pp.reduce((a, v) => a + (v - pp.reduce((x, y) => x + y, 0) / pp.length) ** 2, 0) / pp.length) / (pp.reduce((x, y) => x + y, 0) / pp.length) : null;
    // per beat: the last P before the QRS onset with a plausible PR
    const per = beats.map(b => {
      const on = b.on / fs; const cand = P.filter(t => t < on - 0.03 && on - t < 0.6);
      const t = cand.length ? cand[cand.length - 1] : null; return { t, pr: t != null ? (on - t) * 1000 + onOff * 1000 / fs : null };
    });
    res.perBeat = per;
    const conducted = per.filter(p => p.pr != null && p.pr >= 80 && p.pr <= 480);
    res.fracCond = beats.length ? conducted.length / beats.length : 0;
    const prs = conducted.map(p => p.pr);
    res.prMed = prs.length ? medianOf(prs) : null;
    res.prSD = prs.length > 2 ? Math.sqrt(prs.reduce((a, v) => a + (v - res.prMed) ** 2, 0) / prs.length) : null;
    // P waves not followed by a QRS within 480 ms (excluding the last 0.5 s of the record)
    const T = beats.length ? beats[beats.length - 1].c / fs : 0;
    res.blocked = P.filter(t => t < T - 0.05 && !beats.some(b => b.on / fs > t + 0.06 && b.on / fs - t < 0.48)).length;
    res.used = new Set(per.map(p => p.t).filter(t => t != null)).size;
    return res;
  }

  // ======================================================================= measurements
  // beat centres from slope energy can toggle between the limbs of a wide complex; re-align every beat to the
  // per-lead median template by cross-correlation (summed over all lead windows that hold the beat)
  function alignBeats(D, times, rrMed) {
    const fs = D.fs, segs = allSegs(D); const L = Math.round(Math.min(0.12, rrMed / 4000) * fs), Rt = Math.round(Math.min(0.2, rrMed / 2000 * 0.9) * fs), LG = Math.round(0.05 * fs);
    let t = times.slice();
    for (let it = 0; it < 2; it++) {
      const score = t.map(() => new Float64Array(2 * LG + 1));
      for (const s of segs) {
        const ks = t.map(bt => Math.round((bt - s.t0) * fs)); const ok = k => k - L - LG >= 0 && k + Rt + LG < s.sig.length;
        const use = ks.filter(ok); if (use.length < 2) continue;
        const T = new Float64Array(L + Rt + 1), col = [];
        for (let j = 0; j <= L + Rt; j++) { col.length = 0; for (const k of use) col.push(s.sig[k - L + j]); col.sort((a, b) => a - b); T[j] = col[col.length >> 1]; }
        let tm = 0; for (const v of T) tm += v; tm /= T.length; let tv = 0; for (let j = 0; j < T.length; j++) { T[j] -= tm; tv += T[j] * T[j]; } if (tv < 1e-6) continue;
        const w = s.rhythm ? 2 : 1;
        ks.forEach((k, b) => { if (!ok(k)) return; for (let lg = -LG; lg <= LG; lg++) { let sm = 0, sxx = 0, sxy = 0; for (let j = 0; j <= L + Rt; j++) sm += s.sig[k + lg - L + j]; sm /= T.length; for (let j = 0; j <= L + Rt; j++) { const y = s.sig[k + lg - L + j] - sm; sxx += y * y; sxy += y * T[j]; } score[b][lg + LG] += w * (sxx > 1e-9 ? sxy / Math.sqrt(sxx * tv) : 0); } });
      }
      t = t.map((bt, b) => { const sc = score[b]; let bi = LG; for (let i = 0; i < sc.length; i++) if (sc[i] > sc[bi]) bi = i; return sc[bi] > 0 ? bt + (bi - LG) / fs : bt; });
    }
    return t;
  }
  // ---- are the columns one continuous recording? Some printouts show each column as its own 2.5-s snippet (thick bars
  // at the lead changes): the leads of one column are simultaneous, but the columns are not, and the rhythm strip is
  // yet another stretch. Each column's own beats are compared with the rhythm strip's; if they do not line up, the
  // median beats are built column by column (and rate and rhythm come from the rhythm strip alone).
  function subD(D, names, withRhythm) { const sg = {}; for (const nm of names) if (D.segs[nm]) sg[nm] = D.segs[nm]; if (withRhythm && D.segs.rhythm) sg.rhythm = D.segs.rhythm; return Object.assign({}, D, { segs: sg }); }
  function colGroups(D) {
    const g = new Map();
    for (const nm of LEADS) { const s = D.segs[nm]; if (!s) continue; const k = s.t0.toFixed(2); if (!g.has(k)) g.set(k, { names: [], t0: s.t0, t1: s.t0 + s.sig.length / D.fs }); g.get(k).names.push(nm); }
    return [...g.values()];
  }
  function continuity(D, groups) {
    const rh = D.segs.rhythm && D.segs.rhythm.length ? detectQRS(subD(D, [], true)) : null;
    if (!rh || rh.beats.length < 3 || groups.length < 2) return { disc: false };
    const rt = rh.beats.map(b => b.c / D.fs), bad = [];
    for (const G of groups) {
      const q = detectQRS(subD(D, G.names, false)); if (!q) continue;
      // within one RR (from the rhythm strip) only the strongest detection is a QRS; the others are T waves or bars
      const rrR = rt.length > 1 ? medianOf(rt.slice(1).map((t, k) => t - rt[k])) : 1;
      const cand = q.beats.map(b => ({ t: b.c / D.fs, e: b.e })).filter(b => b.t > G.t0 + 0.16 && b.t < G.t1 - 0.16).sort((a, b) => b.e - a.e), kept = [];
      for (const b of cand) if (b.e > 0.35 * (cand[0] ? cand[0].e : 0) && kept.every(k => Math.abs(k - b.t) > 0.6 * rrR)) kept.push(b.t);
      const lt = kept.sort((a, b) => a - b); G.local = lt;   // lead-change bars sit at the column edges
      if (lt.length < 1) continue;
      const hit = lt.filter(t => rt.some(r => Math.abs(r - t) < 0.11)).length;   // 0.11 s: a wide QRS peaks at different moments in different leads
      if (hit / lt.length < 0.6) bad.push(G);
    }
    // one mismatching column can be a mis-detection; two or more mean the columns are separate snippets
    return { disc: bad.length >= Math.min(2, groups.length - 1), rhythmOnly: true };
  }

  function measure(D, opt) {
    opt = opt || {};
    const fs = D.fs, segs = D.segs;
    const groups = colGroups(D), CT = continuity(D, groups);
    const DA = D; if (CT.disc) D = subD(D, [], true);      // beats, rate, rhythm, P waves: the rhythm strip
    const Q = detectQRS(D);
    if (!Q || Q.beats.length < 2) return { ok: false, hr: 0, rr: [], rrCV: 0, beatTimes: [] };
    const beats = Q.beats;
    let beatTimes = beats.map(b => b.c / fs);
    const rr0 = []; for (let i = 1; i < beatTimes.length; i++) rr0.push((beatTimes[i] - beatTimes[i - 1]) * 1000);
    // one fiducial per beat: align each beat to the lead templates, then shift its detection window with it
    { const al = alignBeats(D, beatTimes, rr0.length ? medianOf(rr0) : 1000);
      beats.forEach((bt, k) => { const d = Math.round((al[k] - beatTimes[k]) * fs); bt.c += d; bt.on += d; bt.off += d; }); beatTimes = al; }
    const rr = []; for (let i = 1; i < beatTimes.length; i++) rr.push((beatTimes[i] - beatTimes[i - 1]) * 1000);
    const rrMed = rr.length ? medianOf(rr) : 1000;
    const rrMean = rr.length ? rr.reduce((a, b) => a + b, 0) / rr.length : 1000;
    const rrCV = rr.length > 2 ? Math.sqrt(rr.reduce((a, b) => a + (b - rrMean) ** 2, 0) / rr.length) / rrMean : 0;
    const hr = 60000 / rrMed;
    // median beats per lead aligned to the beat centres
    const pre = Math.round(Math.min(0.45, rrMed / 1000 * 0.5) * fs), post = Math.round(Math.min(0.55, rrMed / 1000 * 0.75) * fs);
    const med = {};
    // dominant beats only: premature beats (PAC/PVC) are excluded from the median template
    const alT = beatTimes;
    const dom = alT.filter((t, k) => !(k && rr[k - 1] < 0.8 * rrMed));
    let colW = null; if (CT.disc) colW = colMedians(DA, groups, pre, post, rrMed, med);
    else for (const nm of LEADS) {
      const s = segs[nm]; if (!s) continue;
      const acc = new Float64Array(pre + post), cnt = new Float64Array(pre + post); let nb = 0;
      for (const bt of (dom.length >= 2 ? dom : alT)) {
        const k = Math.round((bt - s.t0) * fs); if (k - pre < 0 || k + post > s.sig.length) continue;
        for (let j = 0; j < pre + post; j++) { acc[j] += s.sig[k - pre + j]; cnt[j]++; } nb++;
      }
      if (!nb) for (const bt of beatTimes) { const k = Math.round((bt - s.t0) * fs); const a = Math.max(0, k - pre), b = Math.min(s.sig.length, k + post); if (b - a < (pre + post) * 0.6) continue; for (let j = a; j < b; j++) { acc[j - k + pre] += s.sig[j]; cnt[j - k + pre]++; } nb++; }
      if (!nb) continue;
      const m = new Float64Array(pre + post); for (let j = 0; j < m.length; j++) m[j] = cnt[j] ? acc[j] / cnt[j] : 0;
      const bl = medianOf(m.subarray(0, Math.max(5, Math.round(0.12 * m.length)))); for (let j = 0; j < m.length; j++) m[j] -= bl;
      med[nm] = { sig: m, nb };
    }
    const names = Object.keys(med); if (!names.length) return { ok: false, hr, rr, rrCV, beatTimes };
    const n = pre + post;
    const sv = new Float64Array(n);
    for (const nm of names) { const m = med[nm].sig; for (let j = 1; j < n - 1; j++) sv[j] += Math.abs(m[j + 1] - m[j - 1]); }
    let svmax = 0, imax = pre; for (let j = Math.max(1, pre - Math.round(0.08 * fs)); j < Math.min(n - 1, pre + Math.round(0.08 * fs)); j++) if (sv[j] > svmax) { svmax = sv[j]; imax = j; }
    const svs = Array.from(sv).sort((a, b) => a - b); const svBase = svs[Math.floor(svs.length * 0.1)];
    // QRS onset and offset from the summed slope of all leads (validated against simulated hearts of known activation time,
    // Dec 2026). Onset: back from the steepest point until the slope stays under 4 % of its peak (a slurred start, as in a
    // focal VT or a delta wave, counts). Offset: the last point above 13 % before 34 ms of quiet (the ST segment), so the
    // notches and plateaus of a bundle branch block do not end the QRS early
    const { on, off } = qrsBounds(med, names, n, pre, fs, rrMed);
    let qrs = (off - on) / fs * 1000;
    // separate-snippet columns: the onset is the common aligned one, the width the widest column's own (QRS duration runs
    // from the earliest onset to the latest offset in any lead)
    if (colW && colW.length) { const w = Math.max(...colW); if (typeof window !== 'undefined') window.__colW = colW; on = pre - Math.round(0.035 * fs); off = on + Math.round(w / 1000 * fs); qrs = w; }
    const area = {}, amp = {};
    for (const nm of names) {
      const m = med[nm].sig; let a = 0, mx = -1e9, mn = 1e9, imx = on, imn = on;
      for (let j = on; j <= off; j++) { a += m[j]; if (m[j] > mx) { mx = m[j]; imx = j; } if (m[j] < mn) { mn = m[j]; imn = j; } }
      area[nm] = a / fs * 1000; amp[nm] = { R: Math.max(0, mx), S: Math.min(0, mn), tR: (imx - on) / fs * 1000, tS: (imn - on) / fs * 1000 };
      let ai = 0, at = 0; const w40 = Math.round(0.04 * fs);
      for (let j = on; j < Math.min(off, on + w40); j++) ai += m[j];
      for (let j = Math.max(on, off - w40); j <= off; j++) at += m[j];
      amp[nm].init = ai / fs * 1000; amp[nm].term = at / fs * 1000;
      let a120 = 0; for (let j = on; j < Math.min(n, on + Math.round(0.12 * fs)); j++) a120 += m[j]; amp[nm].int120 = a120 / fs * 1000;
      let ext = 0; for (let j = on + 2; j < off - 2; j++) { const d1 = m[j] - m[j - 2], d2 = m[j + 2] - m[j]; if (d1 * d2 < 0 && Math.abs(d1) + Math.abs(d2) > 0.06) ext++; }
      amp[nm].extrema = ext;
    }
    // J waves (early repolarisation pattern; Macfarlane 2015 consensus as used by Zhang 2017): a notch or slur on the
    // downslope of a prominent R wave with the J peak >= 0.1 mV above baseline, in inferior and/or lateral leads
    const jw = {};
    for (const nm of names) {
      const m = med[nm].sig, a = amp[nm]; if (!a || a.R < 0.25 || !["I", "II", "III", "aVL", "aVF", "V4", "V5", "V6"].includes(nm)) continue;
      const iR = on + Math.round(a.tR / 1000 * fs), j1 = Math.min(n - 3, off + Math.round(0.03 * fs));
      if (iR >= off) continue;
      const base = 0; let notch = null;
      // notch: a local maximum after the R peak, separated from it by a dip
      const jFrom = Math.max(iR + Math.round(0.012 * fs), off - Math.round(0.03 * fs));   // terminal QRS / J point only
      for (let j = jFrom; j <= j1; j++) {
        if (m[j] >= m[j - 1] && m[j] >= m[j + 1] && m[j] - base >= 0.1 && m[j] <= 0.5 * a.R) {
          let dip = Infinity; for (let k = iR; k < j; k++) dip = Math.min(dip, m[k]);
          if (m[j] - dip >= 0.04) { notch = { t: j, amp: m[j] - base }; break; }
        }
      }
      // slur: the downslope flattens abruptly (slope drops to < 35% of the steepest downslope) while still >= 0.1 mV
      let slur = null;
      if (!notch) { let smax = 0; for (let j = iR; j < off; j++) smax = Math.max(smax, m[j] - m[j + 1]);
        const w = Math.max(2, Math.round(0.006 * fs)), slope = (x, y) => (m[x] - m[y]) / (y - x);   // mean downslope x..y
        for (let j = Math.max(iR + w, jFrom); j <= Math.min(j1, off + Math.round(0.01 * fs)) && j + w < n; j++) {
          // abrupt change: steep just before, nearly flat just after, while the J point is still >= 0.1 mV
          if (smax > 0.25 * a.R / (0.02 * fs) && slope(j - w, j) >= 0.55 * smax && Math.abs(slope(j, j + w)) <= 0.2 * smax && m[j] - base >= 0.15 && m[j] < 0.5 * a.R) { slur = { t: j, amp: m[j] - base }; break; } } }
      const J = notch || slur; if (J) jw[nm] = { amp: J.amp, type: notch ? 'notch' : 'slur', ms: (J.t - on) / fs * 1000 };
    }
    const I = area.I ?? (area.aVL != null && area.aVR != null ? area.aVL - area.aVR : 0);
    const F = area.aVF ?? (area.II != null && area.III != null ? (area.II + area.III) / 2 : 0);
    const axis = Math.atan2(F, I) * 180 / Math.PI;
    // QRS width class per beat (narrow beats that come early = PAC candidates)
    // ---- atrial activity, beat by beat
    const AT = atrialAnalysis(D, Q, rrMed, opt);
    let pList = AT ? AT.pBeats.map(p => p.t) : [];
    if (opt.pOverride) pList = opt.pOverride.slice();
    const onOff = AT ? AT.onOff : Math.round(0.045 * fs);
    const AV = avFeatures(pList, beats, fs, onOff);
    // PR: median over conducted beats; QRS onsets come from the multi-lead energy (close to the global onset)
    const pr = AV.prMed != null && AV.fracCond >= 0.5 ? AV.prMed : null;
    const pPresent = AV.fracCond >= 0.5 || (AV.nP >= beats.length * 0.8 && AV.ppCV != null && AV.ppCV < 0.2);
    const pBeats = pList.map(t => { const b = AT && AT.pBeats.find(p => Math.abs(p.t - t) < 0.002); return { t, score: b ? b.score : null, hidden: b ? !!b.hidden : false, user: !b }; });
    let pAmp = 0; { const pl = med.II || med.V1 || med.I; if (pl && pr) { const k = Math.round(on - (pr / 1000) * fs + onOff); if (k > 0 && k < n) pAmp = pl.sig[k]; } }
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
    const aw = atrialWaves(med, on, off, pr, fs, qt, qrs, onOff);
    const tPol = {}; for (const nm of names) { const m = med[nm].sig; let s = 0; for (let j = off + Math.round(0.05 * fs); j < Math.min(n, off + Math.round(0.3 * fs)); j++) s += m[j]; tPol[nm] = s; }
    // per-beat QRS width (from the energy envelope) to separate narrow premature beats from ventricular ones
    const qrsBeat = beats.map(b => (b.off - b.on) / fs * 1000); const eMed = medianOf(beats.map(b => b.e));
    return {
      columnsSeparate: !!CT.disc,
      ok: true, hr, rr, rrMed, rrCV, beatTimes, beats: beats.map((b, k) => ({ t: b.c / fs, on: b.on / fs, off: b.off / fs, qrs: qrsBeat[k], pr: AV.perBeat[k].pr, p: AV.perBeat[k].t, e: b.e / (eMed || 1) })),
      med, pre, post, fs, on, off, qrs, area, amp, axis, jw, pr, pPresent, pAmp, aw, qt, qtc, tPol, nBeats: beatTimes.length,
      pBeats, quality: AT ? AT.quality : null, atrial: AT ? { dbg: AT.dbg, spec: AT.spec, hidden: AT.hidden, pol: AT.pol, tAmp: AT.tAmp, noise: AT.noise, lead: AT.primaryLead, onOff: AT.onOff } : null, av: AV, edited: !!opt.pOverride
    };
  }

  function qrsBounds(med, names, n, pre, fs, rrMed) {
    const sv = new Float64Array(n);
    for (const nm of names) { const m = med[nm].sig; for (let j = 2; j < n - 2; j++) sv[j] += Math.abs(m[j + 2] - m[j - 2]) / 4; }
    let pk = pre, pv = 0; for (let j = Math.max(2, pre - Math.round(0.1 * fs)); j < Math.min(n - 2, pre + Math.round(0.1 * fs)); j++) if (sv[j] > pv) { pv = sv[j]; pk = j; }
    const ss = Array.from(sv).sort((a, b) => a - b), base = ss[Math.floor(n * 0.1)];
    const tOn = base + 0.04 * (pv - base), tOff = base + 0.13 * (pv - base), h = Math.round(0.012 * fs), gap = Math.round(0.034 * fs);
    let on = pk; while (on > Math.max(h, pk - Math.round(0.16 * fs)) && !sv.slice(on - h, on).every(v => v < tOn)) on--;
    const w1 = Math.min(n - 3, pk + Math.round(Math.min(0.26, rrMed / 1000 * 0.65) * fs)); let off = pk, q = 0;
    for (let j = pk; j < w1; j++) { if (sv[j] > tOff) { off = j; q = 0; } else if (++q >= gap) break; }
    return { on, off, pk };
  }
  // median beats column by column: each column's beats come from its own (simultaneous) leads, then every column's
  // median is shifted so its QRS onset sits at the same sample (the onset where the column's summed slope rises)
  function colMedians(D, groups, pre, post, rrMed, med) {
    const fs = D.fs, n = pre + post, target = pre - Math.round(0.035 * fs), widths = [];
    for (const G of groups) {
      let bt = G.local; if (!bt) { const q = detectQRS(subD(D, G.names, false)); bt = q ? q.beats.map(b => b.c / fs) : []; }
      if (!bt.length) continue;
      const al = bt.length >= 2 ? alignBeats(subD(D, G.names, false), bt, rrMed) : bt;
      const gm = {};
      for (const nm of G.names) { const s = D.segs[nm]; const acc = new Float64Array(n), cnt = new Float64Array(n); let nb = 0;
        for (const t of al) { const k = Math.round((t - s.t0) * fs); const a = Math.max(0, k - pre), b = Math.min(s.sig.length, k + post); if (b - a < n * 0.55) continue; for (let j = a; j < b; j++) { acc[j - k + pre] += s.sig[j]; cnt[j - k + pre]++; } nb++; }
        if (!nb) continue; const m = new Float64Array(n); let last = 0;
        for (let j = 0; j < n; j++) { if (cnt[j]) last = acc[j] / cnt[j]; m[j] = cnt[j] ? acc[j] / cnt[j] : last; }
        gm[nm] = { sig: m, nb }; }
      const nms = Object.keys(gm); if (!nms.length) continue;
      // the column's QRS onset: summed slope rises above 15 % of its peak near the centre
      const sv = new Float64Array(n); for (const nm of nms) { const m = gm[nm].sig; for (let j = 1; j < n - 1; j++) sv[j] += Math.abs(m[j + 1] - m[j - 1]); }
      let pk = pre, pv = 0; for (let j = pre - Math.round(0.06 * fs); j < pre + Math.round(0.06 * fs); j++) if (j > 0 && j < n && sv[j] > pv) { pv = sv[j]; pk = j; }
      const svs = Array.from(sv).sort((a, b) => a - b), base = svs[Math.floor(svs.length * 0.1)], th = base + 0.15 * (pv - base);
      let on = pk; while (on > pk - Math.round(0.1 * fs) && sv[on - 1] > th) on--;
      const sh = target - on;
      // this column's own QRS width (its leads are simultaneous): slope back under 12 % after the peak
      { const qb = qrsBounds(gm, nms, n, pk, fs, rrMed); widths.push((qb.off - qb.on) / fs * 1000); }
      for (const nm of nms) { const m = gm[nm].sig, o = new Float64Array(n); for (let j = 0; j < n; j++) o[j] = m[Math.max(0, Math.min(n - 1, j - sh))];
        const bl = medianOf(o.subarray(0, Math.max(5, Math.round(0.12 * n)))); for (let j = 0; j < n; j++) o[j] -= bl; med[nm] = { sig: o, nb: gm[nm].nb }; }
    }
    return widths;
  }

  // ---- atrial waves on the median beat: P wave measures and the atrial repolarization (Ta) wave, after Bhardwaj et al.
  // 2026 (Biomed Eng 71:739). The Ta wave is the atria's T wave: opposite in polarity to P, about a third of its
  // amplitude and 2-3 times its duration, so it runs from the end of P under the QRS into the ST segment. It cannot be
  // seen under the QRS; a natural cubic spline through equidistant points of the PR and ST segments rebuilds it (the
  // paper's best interpolant). It is visible mainly at fast rates, when the PR and ST segments sag.
  function natSpline(xs, ys) {
    const n = xs.length, h = [], al = new Array(n).fill(0), l = new Array(n).fill(1), mu = new Array(n).fill(0), z = new Array(n).fill(0), c = new Array(n).fill(0), b = [], d = [];
    for (let i = 0; i < n - 1; i++) h.push(xs[i + 1] - xs[i]);
    for (let i = 1; i < n - 1; i++) al[i] = 3 / h[i] * (ys[i + 1] - ys[i]) - 3 / h[i - 1] * (ys[i] - ys[i - 1]);
    for (let i = 1; i < n - 1; i++) { l[i] = 2 * (xs[i + 1] - xs[i - 1]) - h[i - 1] * mu[i - 1]; mu[i] = h[i] / l[i]; z[i] = (al[i] - h[i - 1] * z[i - 1]) / l[i]; }
    for (let k = n - 2; k >= 0; k--) { c[k] = z[k] - mu[k] * c[k + 1]; b[k] = (ys[k + 1] - ys[k]) / h[k] - h[k] * (c[k + 1] + 2 * c[k]) / 3; d[k] = (c[k + 1] - c[k]) / (3 * h[k]); }
    return x => { let i = 0; while (i < n - 2 && x > xs[i + 1]) i++; const t = x - xs[i]; return ys[i] + b[i] * t + c[i] * t * t + d[i] * t * t * t; };
  }
  function atrialWaves(med, on, off, pr, fs, qt, qrs, onOff) {
    if (!pr || pr < 60) return null;
    const ms = v => Math.round(v * fs / 1000), out = { leads: {} };
    for (const nm of ['II', 'I', 'aVF', 'III', 'aVL', 'aVR', 'V1']) {
      const mb = med[nm]; if (!mb) continue; const s = mb.sig, n = s.length;
      const pOn = on - ms(pr); if (pOn - ms(12) < 0) continue;
      let base = 0; for (let j = pOn - ms(12); j <= pOn; j++) base += s[j]; base /= ms(12) + 1;
      // P peak and P offset (back within 15 % of the peak)
      // search near the reader's P marker (P onset + onOff): at fast rates the P wave rides on the previous T wave
      const mk = pOn + (onOff || ms(45)), a0 = Math.max(pOn + ms(5), mk - ms(30)), a1 = Math.min(on - ms(20), mk + ms(30));
      let pk = mk, pv = 0; for (let j = a0; j < a1; j++) if (Math.abs(s[j] - base) > Math.abs(pv)) { pv = s[j] - base; pk = j; }
      if (!pv) continue;
      let pOff = on - ms(10); for (let j = pk; j < on - ms(10); j++) if (Math.sign(s[j] - base) !== Math.sign(pv) || Math.abs(s[j] - base) < 0.15 * Math.abs(pv)) { pOff = j; break; }
      let pArea = 0; for (let j = pOn; j <= pOff; j++) pArea += s[j] - base; pArea /= fs;      // mV·s
      const L = { pAmp: pv * 1000, pDur: (pOff - pOn) / fs * 1000, pPeak: (pk - pOn) / fs * 1000, pArea: pArea * 1e6 };
      // spline anchors every 10 ms: PR segment (P offset to 10 ms before the QRS) and early ST segment (J+40 ms to before
      // the T upstroke: at most J+100 ms, and no later than a third of the way from J to the end of T)
      const st = 10, X = [], Y = [];
      for (let j = pOff; j <= on - ms(10); j += ms(st)) { X.push(j); Y.push(s[j] - base); }
      const nPR = X.length, stEnd = Math.min(off + ms(100), qt && qrs ? off + ms((qt - qrs) / 3) : off + ms(80), n - 1);
      for (let j = off + ms(40); j <= stEnd; j += ms(st)) { X.push(j); Y.push(s[j] - base); }
      if (nPR >= 2 && X.length - nPR >= 2) {
        const f = natSpline(X, Y), sg = -Math.sign(pv); let tk = pOff, tv = 0, tOff = X[X.length - 1];
        for (let j = pOff; j <= X[X.length - 1]; j++) { const v = f(j); if (v * sg > tv * sg) { tv = v; tk = j; } }
        for (let j = tk; j <= X[X.length - 1]; j++) if (f(j) * sg <= 0) { tOff = j; break; }
        const amp = Math.abs(tv) * 1000;                                              // µV
        if (tv * sg > 0 && amp >= 8) {
          const dur = (tOff - pOff) / fs * 1000, area = amp * dur / 2;
          L.ta = { amp, peak: (tk - pOff) / fs * 1000, dur, area, durAmp: dur / amp, areaDur: area / dur, r21: (tOff - tk) / Math.max(1, tk - pOff), onset: pOff, peakAt: tk, offset: tOff, curve: X.map((x, q) => [x, Y[q] + base]), base, stAt60: (s[Math.min(n - 1, off + ms(60))] - base) * 1000 };
        }
      }
      L.pOn = pOn; L.pOff = pOff; L.base = base; out.leads[nm] = L;
    }
    const g = nm => out.leads[nm] ? out.leads[nm].pArea : null;
    const I = g('I') ?? (g('aVL') != null && g('aVR') != null ? g('aVL') - g('aVR') : null), F = g('aVF') ?? (g('II') != null && g('III') != null ? (g('II') + g('III')) / 2 : null);
    if (I != null && F != null && (I || F)) out.pAxis = Math.atan2(F, I) * 180 / Math.PI;
    const d = Object.values(out.leads).map(q => q.pDur); if (d.length >= 3) out.pDisp = Math.max(...d) - Math.min(...d);
    out.main = out.leads.II || out.leads.I || out.leads.aVF || null;
    return Object.keys(out.leads).length ? out : null;
  }

  // legacy single-lead detector kept for callers outside the reader
  function detectBeats(sig, fs) {
    const D = { fs, segs: { rhythm: [{ name: 'II', rhythm: true, sig, t0: 0, fs }] } }; const Q = detectQRS(D);
    return Q ? Q.beats.map(b => b.c) : [];
  }

  const api = { digitize, measure, prepare, LAYOUTS, LEADS, detectBeats, _masks: masks };
  if (typeof module !== 'undefined') module.exports = api; else root.ECGDigitizer = api;
})(this);
