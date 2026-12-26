/* TraceNet: a small convolutional network that marks EKG trace pixels (vs grid, text, paper, background).
   Trained on synthetic printouts/photos rendered from PTB-XL; weights in model/tracenet.bin + .json.
   Runs on the CPU in plain JavaScript, ~4 px/mm input. */
(function (root) {
  'use strict';
  let NET = null;

  async function load(base) {
    base = base || '../model/';
    const [spec, buf] = await Promise.all([
      fetch(base + 'tracenet.json').then(r => { if (!r.ok) throw new Error('tracenet.json ' + r.status); return r.json(); }),
      fetch(base + 'tracenet.bin').then(r => { if (!r.ok) throw new Error('tracenet.bin ' + r.status); return r.arrayBuffer(); })
    ]);
    NET = make(spec, new Float32Array(buf));
    return NET;
  }

  function make(spec, W) {
    const L = {};
    for (const l of spec.layers) L[l.name] = { kind: l.kind, cin: l.cin, cout: l.cout, k: l.k, dil: l.dil,
      w: W.subarray(l.w, l.w + (l.kind === 'dw' ? l.cout * 9 : l.cout * l.cin * l.k * l.k)), b: W.subarray(l.b, l.b + l.cout) };
    return { L, spec };
  }

  // ---------- primitive ops on CHW Float32Arrays ----------
  function conv3(x, C, H, Wd, l) {            // full 3x3 conv, pad 1, + bias + ReLU (first layer, cin = 3)
    const n = H * Wd, y = new Float32Array(l.cout * n), w = l.w;
    for (let co = 0; co < l.cout; co++) {
      const yo = co * n; y.fill(l.b[co], yo, yo + n);
      for (let ci = 0; ci < C; ci++) {
        const xo = ci * n;
        for (let ky = 0; ky < 3; ky++) for (let kx = 0; kx < 3; kx++) {
          const wv = w[((co * C + ci) * 3 + ky) * 3 + kx]; if (wv === 0) continue;
          const dy = ky - 1, dx = kx - 1;
          const ya = Math.max(0, -dy), yb = Math.min(H, H - dy), xa = Math.max(0, -dx), xb = Math.min(Wd, Wd - dx);
          for (let yy = ya; yy < yb; yy++) { const ro = yo + yy * Wd, ri = xo + (yy + dy) * Wd + dx; for (let xx = xa; xx < xb; xx++) y[ro + xx] += wv * x[ri + xx]; }
        }
      }
      for (let i = yo; i < yo + n; i++) if (y[i] < 0) y[i] = 0;
    }
    return y;
  }

  function dw3(x, C, H, Wd, l) {              // depthwise 3x3, dilation d, pad d, + bias + ReLU (row by row; 3 taps per pass)
    const n = H * Wd, y = new Float32Array(C * n), d = l.dil, w = l.w;
    for (let c = 0; c < C; c++) {
      const o = c * n, bc = l.b[c];
      for (let yy = 0; yy < H; yy++) {
        const ro = o + yy * Wd; y.fill(bc, ro, ro + Wd);
        for (let ky = 0; ky < 3; ky++) {
          const sy = yy + (ky - 1) * d; if (sy < 0 || sy >= H) continue; const ri = o + sy * Wd;
          const w0 = w[c * 9 + ky * 3], w1 = w[c * 9 + ky * 3 + 1], w2 = w[c * 9 + ky * 3 + 2];
          const e = Math.min(d, Wd);
          for (let xx = 0; xx < e; xx++) y[ro + xx] += w1 * x[ri + xx] + (xx + d < Wd ? w2 * x[ri + xx + d] : 0);
          for (let xx = d; xx < Wd - d; xx++) y[ro + xx] += w0 * x[ri + xx - d] + w1 * x[ri + xx] + w2 * x[ri + xx + d];
          for (let xx = Math.max(e, Wd - d); xx < Wd; xx++) y[ro + xx] += w1 * x[ri + xx] + (xx - d >= 0 ? w0 * x[ri + xx - d] : 0);
        }
        for (let xx = ro; xx < ro + Wd; xx++) if (y[xx] < 0) y[xx] = 0;
      }
    }
    return y;
  }

  // 1x1 conv over the channel-concatenation of inputs [{x, C, off}] without a concat buffer.
  // Blocked over pixels (cache) and over 4 output channels at a time (each input value is read once per 4 MACs).
  function pw(inputs, n, l, relu, withBias) {
    const y = new Float32Array(l.cout * n), w = l.w, cinT = l.cin, B = 512, CO = l.cout;
    const a0 = new Float32Array(B), a1 = new Float32Array(B), a2 = new Float32Array(B), a3 = new Float32Array(B), A = [a0, a1, a2, a3];
    for (let p0 = 0; p0 < n; p0 += B) {
      const m = Math.min(B, n - p0);
      for (let co = 0; co < CO; co += 4) {
        const k = Math.min(4, CO - co);
        for (let j = 0; j < 4; j++) { const bv = (j < k && withBias !== false) ? l.b[co + j] : 0; A[j].fill(bv, 0, m); }
        for (const inp of inputs) {
          const x = inp.x;
          for (let ci = 0; ci < inp.C; ci++) {
            const c = inp.off + ci, xo = ci * n + p0;
            const w0 = w[co * cinT + c], w1 = k > 1 ? w[(co + 1) * cinT + c] : 0, w2 = k > 2 ? w[(co + 2) * cinT + c] : 0, w3 = k > 3 ? w[(co + 3) * cinT + c] : 0;
            for (let i = 0; i < m; i++) { const v = x[xo + i]; a0[i] += w0 * v; a1[i] += w1 * v; a2[i] += w2 * v; a3[i] += w3 * v; }
          }
        }
        for (let j = 0; j < k; j++) {
          const yo = (co + j) * n + p0, aj = A[j];
          if (relu) for (let i = 0; i < m; i++) { const v = aj[i]; y[yo + i] = v > 0 ? v : 0; }
          else y.set(aj.subarray(0, m), yo);
        }
      }
    }
    return y;
  }

  function pool2(x, C, H, Wd) {
    const h = H >> 1, w = Wd >> 1, y = new Float32Array(C * h * w);
    for (let c = 0; c < C; c++) { const o = c * H * Wd, p = c * h * w;
      for (let yy = 0; yy < h; yy++) { const r0 = o + 2 * yy * Wd, r1 = r0 + Wd, q = p + yy * w;
        for (let xx = 0; xx < w; xx++) { const a = r0 + 2 * xx, b = r1 + 2 * xx; let m = x[a]; if (x[a + 1] > m) m = x[a + 1]; if (x[b] > m) m = x[b]; if (x[b + 1] > m) m = x[b + 1]; y[q + xx] = m; } } }
    return y;
  }

  // y_hi += nearest-upsample(lo)  (both C channels; hi is H x W, lo is H/2 x W/2), then ReLU
  function addUpRelu(hi, lo, C, H, Wd) {
    const h = H >> 1, w = Wd >> 1;
    for (let c = 0; c < C; c++) { const o = c * H * Wd, p = c * h * w;
      for (let yy = 0; yy < H; yy++) { const r = o + yy * Wd, s = p + (yy >> 1) * w; for (let xx = 0; xx < Wd; xx++) { const v = hi[r + xx] + lo[s + (xx >> 1)]; hi[r + xx] = v > 0 ? v : 0; } } }
    return hi;
  }

  function ds(x, C, H, Wd, L, name) { const a = dw3(x, C, H, Wd, L[name + '.dw']); return pw([{ x: a, C, off: 0 }], H * Wd, L[name + '.pw'], true); }

  // decoder entry: relu(W·[up(lo), skip] + b) computed as up(W_lo·lo) + (W_skip·skip + b)
  function fuse(lo, Clo, skip, Cs, H, Wd, l) {
    const loPart = pw([{ x: lo, C: Clo, off: 0 }], (H >> 1) * (Wd >> 1), l, false, false);
    const hi = pw([{ x: skip, C: Cs, off: Clo }], H * Wd, l, false, true);
    return addUpRelu(hi, loPart, l.cout, H, Wd);
  }

  // x: Float32Array CHW (3 x H x W, RGB 0..1); H, W multiples of 8. Returns logits (H x W).
  function forward(x, H, Wd, net) {
    const { L } = net || NET, c = (net || NET).spec.channels;
    const H1 = H >> 1, W1 = Wd >> 1, H2 = H >> 2, W2 = Wd >> 2, H3 = H >> 3, W3 = Wd >> 3;
    let e0 = conv3(x, 3, H, Wd, L['e0.0']); e0 = ds(e0, c[0], H, Wd, L, 'e0.1');
    let e1 = pool2(e0, c[0], H, Wd); e1 = ds(e1, c[0], H1, W1, L, 'e1.0'); e1 = ds(e1, c[1], H1, W1, L, 'e1.1');
    let e2 = pool2(e1, c[1], H1, W1); e2 = ds(e2, c[1], H2, W2, L, 'e2.0'); e2 = ds(e2, c[2], H2, W2, L, 'e2.1');
    let e3 = pool2(e2, c[2], H2, W2); e3 = ds(e3, c[2], H3, W3, L, 'e3.0'); e3 = ds(e3, c[3], H3, W3, L, 'e3.1'); e3 = ds(e3, c[3], H3, W3, L, 'e3.2');
    let d2 = fuse(e3, c[3], e2, c[2], H2, W2, L['d2.0']); e3 = e2 = null; d2 = ds(d2, c[2], H2, W2, L, 'd2.1');
    let d1 = fuse(d2, c[2], e1, c[1], H1, W1, L['d1.0']); d2 = e1 = null; d1 = ds(d1, c[1], H1, W1, L, 'd1.1');
    let d0 = fuse(d1, c[1], e0, c[0], H, Wd, L['d0.0']); d1 = e0 = null; d0 = ds(d0, c[0], H, Wd, L, 'd0.1');
    return pw([{ x: d0, C: c[0], off: 0 }], H * Wd, L.head, false);
  }

  // Trace mask for an RGBA image {width,height,data} whose grid is pxPerMm pixels per mm. Returns Uint8Array (0/1) at full size.
  function maskFor(img, pxPerMm, opt) {
    opt = opt || {}; if (!NET) throw new Error('TraceNet not loaded');
    const target = opt.pxmm || 4.2, s = Math.min(1, target / pxPerMm);
    const W0 = img.width, H0 = img.height, Wd = Math.max(8, Math.round(W0 * s / 8) * 8), H = Math.max(8, Math.round(H0 * s / 8) * 8);
    const sx = W0 / Wd, sy = H0 / H, n = H * Wd, x = new Float32Array(3 * n), src = img.data;
    // box-filter downsample to the network's scale
    for (let yy = 0; yy < H; yy++) {
      const ya = Math.floor(yy * sy), yb = Math.max(ya + 1, Math.min(H0, Math.floor((yy + 1) * sy)));
      for (let xx = 0; xx < Wd; xx++) {
        const xa = Math.floor(xx * sx), xb = Math.max(xa + 1, Math.min(W0, Math.floor((xx + 1) * sx)));
        let r = 0, g = 0, b = 0, k = 0;
        for (let v = ya; v < yb; v++) for (let u = xa; u < xb; u++) { const p = (v * W0 + u) * 4; r += src[p]; g += src[p + 1]; b += src[p + 2]; k++; }
        const q = yy * Wd + xx; x[q] = r / (255 * k); x[n + q] = g / (255 * k); x[2 * n + q] = b / (255 * k);
      }
    }
    const lg = forward(x, H, Wd);
    // bilinear upsample of the logit map back to full size, threshold at p = 0.5 (logit 0)
    const out = new Uint8Array(W0 * H0), thr = opt.logit || 0;
    for (let v = 0; v < H0; v++) {
      const fy = Math.min(H - 1, Math.max(0, (v + 0.5) / sy - 0.5)), y0 = Math.floor(fy), y1 = Math.min(H - 1, y0 + 1), ty = fy - y0;
      for (let u = 0; u < W0; u++) {
        const fx = Math.min(Wd - 1, Math.max(0, (u + 0.5) / sx - 0.5)), x0 = Math.floor(fx), x1 = Math.min(Wd - 1, x0 + 1), tx = fx - x0;
        const a = lg[y0 * Wd + x0] * (1 - tx) + lg[y0 * Wd + x1] * tx, b = lg[y1 * Wd + x0] * (1 - tx) + lg[y1 * Wd + x1] * tx;
        if (a * (1 - ty) + b * ty > thr) out[v * W0 + u] = 1;
      }
    }
    return out;
  }

  const api = { load, make, forward, maskFor, get ready() { return !!NET; }, _set(n) { NET = n; } };
  if (typeof module !== 'undefined') module.exports = api; else root.TraceNet = api;
})(typeof self !== 'undefined' ? self : this);
