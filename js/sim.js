(function () {
'use strict';
const $ = s => document.querySelector(s);
const HE = window.HeartEngine, DG = window.ECGDigitizer, IP = window.ECGInterpret;
const LEADS = ['I', 'II', 'III', 'aVR', 'aVL', 'aVF', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];
const S = { H: null, sim: null, scen: null, rec: null, meas: null, interp: null, t: 0, playing: true, speed: 0.12, mode: 'wave',
  showCS: true, showPurk: true, transp: true, labels: false, clip: false, clipOff: 0, timeline: null, vtCands: [], pr0: 160, qt0: 380, img: null, dig: null };
window.__S = S;

// ---------------------------------------------------------------- assets
async function loadAssets() {
  const [hr, br] = await Promise.all([fetch('assets/heart.json'), fetch('assets/heart.bin')]);
  if (!hr.ok || !br.ok) throw new Error('model files could not be loaded');
  const hdr = await hr.json();
  const bin = new Uint8Array(await br.arrayBuffer());
  let buf;
  if (bin[0] === 0x1f && bin[1] === 0x8b) { const ds = new DecompressionStream('gzip'); buf = await new Response(new Blob([bin]).stream().pipeThrough(ds)).arrayBuffer(); }
  else buf = bin.buffer; // already decompressed by the server
  const T = { u1: Uint8Array, u2: Uint16Array, i2: Int16Array };
  const A = Object.assign({}, hdr);
  for (const [k, [off, t, n]] of Object.entries(hdr.fields)) A[k] = new T[t](buf, off, n);
  return A;
}

// Laplacian smoothing of a polyline graph (edge list as flat pairs); nodes of degree 1 stay put, branch points move
// gently. Returns new positions; used only for drawing.
function smoothPolyGraph(pos, E, n, iters) {
  const nb = Array.from({ length: n }, () => []);
  for (let k = 0; k < E.length; k += 2) { const a = E[k], b = E[k + 1]; if (a == null || b == null || a === b) continue; nb[a].push(b); nb[b].push(a); }
  let P = Float32Array.from(pos.subarray ? pos.subarray(0, n * 3) : pos.slice(0, n * 3));
  for (let it = 0; it < iters; it++) {
    const Q = Float32Array.from(P);
    for (let i = 0; i < n; i++) { const l = nb[i]; if (l.length < 2) continue; const w = l.length === 2 ? 0.5 : 0.2;
      let x = 0, y = 0, z = 0; for (const j of l) { x += P[3*j]; y += P[3*j+1]; z += P[3*j+2]; }
      Q[3*i] += w * (x / l.length - P[3*i]); Q[3*i+1] += w * (y / l.length - P[3*i+1]); Q[3*i+2] += w * (z / l.length - P[3*i+2]); }
    P = Q;
  }
  return P;
}
// ---------------------------------------------------------------- math
const M4 = {
  persp(f, a, n, fr) { const t = 1 / Math.tan(f / 2); return [t / a, 0, 0, 0, 0, t, 0, 0, 0, 0, (fr + n) / (n - fr), -1, 0, 0, 2 * fr * n / (n - fr), 0]; },
  look(e, c, u) { let z = norm(sub(e, c)), x = norm(cross(u, z)), y = cross(z, x); return [x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -dot(x, e), -dot(y, e), -dot(z, e), 1]; },
  mul(a, b) { const o = new Array(16).fill(0); for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) for (let k = 0; k < 4; k++) o[j * 4 + i] += a[k * 4 + i] * b[j * 4 + k]; return o; },
  inv(m) { const inv = new Array(16); const [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15]=m;
    inv[0]=a5*a10*a15-a5*a11*a14-a9*a6*a15+a9*a7*a14+a13*a6*a11-a13*a7*a10; inv[4]=-a4*a10*a15+a4*a11*a14+a8*a6*a15-a8*a7*a14-a12*a6*a11+a12*a7*a10;
    inv[8]=a4*a9*a15-a4*a11*a13-a8*a5*a15+a8*a7*a13+a12*a5*a11-a12*a7*a9; inv[12]=-a4*a9*a14+a4*a10*a13+a8*a5*a14-a8*a6*a13-a12*a5*a10+a12*a6*a9;
    inv[1]=-a1*a10*a15+a1*a11*a14+a9*a2*a15-a9*a3*a14-a13*a2*a11+a13*a3*a10; inv[5]=a0*a10*a15-a0*a11*a14-a8*a2*a15+a8*a3*a14+a12*a2*a11-a12*a3*a10;
    inv[9]=-a0*a9*a15+a0*a11*a13+a8*a1*a15-a8*a3*a13-a12*a1*a11+a12*a3*a9; inv[13]=a0*a9*a14-a0*a10*a13-a8*a1*a14+a8*a2*a13+a12*a1*a10-a12*a2*a9;
    inv[2]=a1*a6*a15-a1*a7*a14-a5*a2*a15+a5*a3*a14+a13*a2*a7-a13*a3*a6; inv[6]=-a0*a6*a15+a0*a7*a14+a4*a2*a15-a4*a3*a14-a12*a2*a7+a12*a3*a6;
    inv[10]=a0*a5*a15-a0*a7*a13-a4*a1*a15+a4*a3*a13+a12*a1*a7-a12*a3*a5; inv[14]=-a0*a5*a14+a0*a6*a13+a4*a1*a14-a4*a2*a13-a12*a1*a6+a12*a2*a5;
    inv[3]=-a1*a6*a11+a1*a7*a10+a5*a2*a11-a5*a3*a10-a9*a2*a7+a9*a3*a6; inv[7]=a0*a6*a11-a0*a7*a10-a4*a2*a11+a4*a3*a10+a8*a2*a7-a8*a3*a6;
    inv[11]=-a0*a5*a11+a0*a7*a9+a4*a1*a11-a4*a3*a9-a8*a1*a7+a8*a3*a5; inv[15]=a0*a5*a10-a0*a6*a9-a4*a1*a10+a4*a2*a9+a8*a1*a6-a8*a2*a5;
    const det=a0*inv[0]+a1*inv[4]+a2*inv[8]+a3*inv[12]; return inv.map(v=>v/det); }
};
function sub(a, b) { return [a[0] - b[0], a[1] - b[1], a[2] - b[2]]; }
function cross(a, b) { return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]; }
function dot(a, b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
function norm(a) { const l = Math.hypot(a[0], a[1], a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; }

// ---------------------------------------------------------------- WebGL
let gl, cv3, progMesh, progPts, G = {};
const VS_MESH = `attribute vec3 p;attribute vec3 n;attribute vec3 c;uniform mat4 mvp;uniform mat4 mv;varying vec3 vn;varying vec3 vc;varying vec3 wp;varying vec3 vv;
void main(){gl_Position=mvp*vec4(p,1.);vn=(mv*vec4(n,0.)).xyz;vc=c;wp=p;vv=-(mv*vec4(p,1.)).xyz;}`;
const FS_MESH = `precision mediump float;varying vec3 vn;varying vec3 vc;varying vec3 wp;varying vec3 vv;uniform float alpha;uniform vec4 clip;uniform float useClip;
void main(){ if(useClip>0.5 && dot(vec4(wp,1.),clip)>0.) discard; vec3 N=normalize(vn); vec3 V=normalize(vv); if(!gl_FrontFacing) N=-N;
 float d=max(dot(N,normalize(vec3(.3,.5,1.))),0.); float r=pow(1.-max(dot(N,V),0.),2.);
 vec3 col=vc*(.35+.75*d)+vec3(.25,.3,.4)*r*.6 + vec3(1.)*pow(max(dot(reflect(-normalize(vec3(.3,.5,1.)),N),V),0.),24.)*.18;
 gl_FragColor=vec4(col, alpha + (1.-alpha)*r*.5);}`;
const VS_PTS = `attribute vec3 p;attribute vec3 c;attribute float s;uniform mat4 mvp;uniform float scale;varying vec3 vc;
void main(){gl_Position=mvp*vec4(p,1.);gl_PointSize=max(1.5,s*scale/gl_Position.w);vc=c;}`;
const FS_PTS = `precision mediump float;varying vec3 vc;uniform float round;void main(){vec2 q=gl_PointCoord-.5; float r=dot(q,q); if(round>.5 && r>.25) discard; float sh=round>.5? (1.-r*1.6):1.; gl_FragColor=vec4(vc*sh,1.);}`;
function mkProg(vs, fs) {
  const p = gl.createProgram();
  for (const [t, src] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) { const s = gl.createShader(t); gl.shaderSource(s, src); gl.compileShader(s); if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s)); gl.attachShader(p, s); }
  gl.linkProgram(p); return p;
}
function buf(data, target) { const b = gl.createBuffer(); gl.bindBuffer(target || gl.ARRAY_BUFFER, b); gl.bufferData(target || gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW); return b; }
function attr(prog, name, b, size) { const l = gl.getAttribLocation(prog, name); if (l < 0) return; gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.enableVertexAttribArray(l); gl.vertexAttribPointer(l, size, gl.FLOAT, false, 0, 0); }

function initGL() {
  cv3 = $('#view');
  gl = cv3.getContext('webgl', { antialias: true, alpha: false, premultipliedAlpha: false });
  if (!gl) { $('#view-msg').textContent = 'WebGL is not available in this browser.'; return; }
  gl.getExtension('OES_element_index_uint');
  progMesh = mkProg(VS_MESH, FS_MESH); progPts = mkProg(VS_PTS, FS_PTS);
  const A = S.H.A, K = HE.K;
  const nv = A.sv.length / 3;
  const P = new Float32Array(nv * 3); for (let i = 0; i < nv * 3; i++) P[i] = A.sv[i] / 20 * K;
  const Nn = new Float32Array(nv * 3);
  const F = A.sf;
  for (let f = 0; f < F.length; f += 3) {
    const a = F[f], b = F[f + 1], c = F[f + 2];
    const e1 = [P[3*b]-P[3*a], P[3*b+1]-P[3*a+1], P[3*b+2]-P[3*a+2]], e2 = [P[3*c]-P[3*a], P[3*c+1]-P[3*a+1], P[3*c+2]-P[3*a+2]];
    const n = cross(e1, e2); for (const v of [a, b, c]) { Nn[3*v] += n[0]; Nn[3*v+1] += n[1]; Nn[3*v+2] += n[2]; }
  }
  for (let i = 0; i < nv; i++) { const l = Math.hypot(Nn[3*i], Nn[3*i+1], Nn[3*i+2]) || 1; Nn[3*i] /= l; Nn[3*i+1] /= l; Nn[3*i+2] /= l; }
  G.nv = nv; G.P = P; G.F = F; G.Nrm = Nn;
  G.mesh = { p: buf(P), n: buf(Nn), c: buf(new Float32Array(nv * 3)), i: buf(new Uint16Array(F), gl.ELEMENT_ARRAY_BUFFER), n_i: F.length };
  G.colM = new Float32Array(nv * 3);
  // centre
  let c = [0, 0, 0]; for (let i = 0; i < nv; i++) { c[0] += P[3*i]; c[1] += P[3*i+1]; c[2] += P[3*i+2]; }
  G.center = c.map(v => v / nv);
  // conduction system: edges as dense point sprites (thick, round) + Purkinje dots
  const H = S.H, E = A.cs_e, Cc = A.cs_c;
  // display-only smoothing: the paths were traced on the voxel grid and turn in right-angle steps
  const cp = smoothPolyGraph(H.cpos, E, H.cpos.length / 3, 10);
  const fastIds = [...new Set(Array.from(A.fast).filter((_, k) => k % 3 !== 2))], fIdx = new Map(fastIds.map((v, k) => [v, k]));
  const fP = new Float32Array(fastIds.length * 3); fastIds.forEach((v, k) => { fP[3*k] = H.pos[3*v]; fP[3*k+1] = H.pos[3*v+1]; fP[3*k+2] = H.pos[3*v+2]; });
  const fE = []; for (let k = 0; k < A.fast.length; k += 3) fE.push(fIdx.get(A.fast[k]), fIdx.get(A.fast[k + 1]));
  const fS = smoothPolyGraph(fP, fE, fastIds.length, 10);
  const fpos = i => { const k = fIdx.get(i); return [fS[3*k], fS[3*k+1], fS[3*k+2]]; };
  const pts = [], node = [], size = [], cls = [];
  for (let k = 0; k < E.length; k += 2) {
    const a = E[k], b = E[k + 1], cl = Cc[k / 2];
    const pa = [cp[3*a], cp[3*a+1], cp[3*a+2]], pb = [cp[3*b], cp[3*b+1], cp[3*b+2]];
    const L = Math.hypot(pb[0]-pa[0], pb[1]-pa[1], pb[2]-pa[2]);
    const step = cl >= 8 && cl !== 10 ? 0.9 : 0.55; const n = Math.max(1, Math.ceil(L / step));
    for (let q = 0; q < n; q++) { const f = q / n; pts.push(pa[0]+(pb[0]-pa[0])*f, pa[1]+(pb[1]-pa[1])*f, pa[2]+(pb[2]-pa[2])*f); node.push(f < 0.5 ? a : b); size.push(cl >= 8 && cl !== 10 ? 1.1 : (cl === 1 ? 5.0 : 2.3)); cls.push(cl); }
  }
  // fast atrial pathways and nodes (SA)
  for (let k = 0; k < A.fast.length; k += 3) { const a = A.fast[k], b = A.fast[k + 1], pa = fpos(a), pb = fpos(b);
    const L = Math.hypot(pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2]), n = Math.max(1, Math.round(L / 1.6));
    for (let q = 0; q < n; q++) { const f = q / n; pts.push(pa[0] + (pb[0] - pa[0]) * f, pa[1] + (pb[1] - pa[1]) * f, pa[2] + (pb[2] - pa[2]) * f); node.push(-1 - (f < 0.5 ? a : b)); size.push(FAST_SIZE[A.fast[k + 2]] || 1.8); cls.push(FAST_CLS[A.fast[k + 2]] || 21); } }
  pts.push(H.pos[3*A.sa], H.pos[3*A.sa+1], H.pos[3*A.sa+2]); node.push(-1 - A.sa); size.push(5.5); cls.push(22);
  const nP = node.length, ord = [...Array(nP).keys()].sort((a, b) => ((cls[a] === 8 || cls[a] === 9) ? 1 : 0) - ((cls[b] === 8 || cls[b] === 9) ? 1 : 0));
  const P2 = new Float32Array(nP * 3), S2 = new Float32Array(nP), N2 = [], C2 = [];
  ord.forEach((o, k) => { P2[3*k] = pts[3*o]; P2[3*k+1] = pts[3*o+1]; P2[3*k+2] = pts[3*o+2]; S2[k] = size[o]; N2.push(node[o]); C2.push(cls[o]); });
  G.cs = { p: buf(P2), c: buf(new Float32Array(nP * 3)), s: buf(S2), n: nP, node: N2, cls: C2 };
  G.csMainN = C2.findIndex(c => c === 8 || c === 9); if (G.csMainN < 0) G.csMainN = nP;
  G.csCol = new Float32Array(pts.length);
  // myocardial voxels for cut-away section
  G.vox = { p: buf(H.pos.slice(0, H.N * 3)), c: buf(new Float32Array(H.N * 3)), s: buf(new Float32Array(H.N).fill(A.hv * K * 1.3)), n: H.N };
  G.voxCol = new Float32Array(H.N * 3);
  G.mark = { p: buf(new Float32Array(30)), c: buf(new Float32Array(30)), s: buf(new Float32Array(10)), n: 0 };
  // labels: positions for anatomy
  const lab = {}; const add = (k, p) => { (lab[k] = lab[k] || []).push(p); };
  for (let k = 0; k < E.length; k += 2) { const b = E[k + 1], cl = Cc[k / 2]; add(cl, [cp[3*b], cp[3*b+1], cp[3*b+2]]); }
  const mid = arr => arr[Math.floor(arr.length * 0.5)];
  G.labels = [['SA node', [H.pos[3*A.sa], H.pos[3*A.sa+1], H.pos[3*A.sa+2]]], ['AV node', [cp[0], cp[1], cp[2]]], ['His bundle', lab[2][1] || mid(lab[2])], ['Left bundle', lab[4][lab[4].length - 1]],
    ['Left anterior fascicle', lab[5][lab[5].length - 1]], ['Left posterior fascicle', lab[6][lab[6].length - 1]], ['Right bundle', mid(lab[3])], ['Moderator band', mid(lab[10])],
    ...atrialPathLabels(A, H),
    ['Flutter circuit', 'flAnn'], ['Cavotricuspid isthmus', 'flCTI'],
    ['LSPV', 'pv0'], ['LIPV', 'pv1'], ['RSPV', 'pv2'], ['RIPV', 'pv3'], ['J-wave / early repolarization region', 'er']];
  const box = $('#labels'); box.innerHTML = '';
  G.labelEls = G.labels.map(([t]) => { const d = document.createElement('div'); d.className = 'lab'; d.textContent = t; box.appendChild(d); return d; });
  G.cam = { yaw: 0.25, pitch: 0.12, dist: 265, target: G.center.slice() };
  bindControls();
}


function cameraMats() {
  const w = cv3.clientWidth, h = cv3.clientHeight, dpr = Math.min(2, window.devicePixelRatio || 1);
  if (cv3.width !== Math.round(w * dpr) || cv3.height !== Math.round(h * dpr)) { cv3.width = Math.round(w * dpr); cv3.height = Math.round(h * dpr); }
  const c = G.cam, t = c.target;
  const eye = [t[0] + c.dist * Math.sin(c.yaw) * Math.cos(c.pitch), t[1] + c.dist * Math.sin(c.pitch), t[2] + c.dist * Math.cos(c.yaw) * Math.cos(c.pitch)];
  const V = M4.look(eye, t, [0, 1, 0]), P = M4.persp(0.62, w / h, 5, 2000);
  return { V, P, MVP: M4.mul(P, V), eye, w, h, dpr };
}

// ---------------------------------------------------------------- colours
function hsv(h, s, v) { const f = (n, k = (n + h * 6) % 6) => v - v * s * Math.max(Math.min(k, 4 - k, 1), 0); return [f(5), f(3), f(1)]; }
const REST = [0.42, 0.18, 0.2], REST_A = [0.48, 0.3, 0.26];
function stateColor(tau, at, rt, atrial, out, o) {
  if (!isFinite(at)) { out[o] = 0.33; out[o+1] = 0.33; out[o+2] = 0.36; return; }
  const base = atrial ? REST_A : REST;
  if (S.mode === 'act') { // isochronal activation map
    const span = atrial ? Math.max(1, S.sim.amax - S.sim.amin) : Math.max(1, S.sim.vmax - S.sim.vmin);
    const t0 = atrial ? S.sim.amin : S.sim.vmin;
    let f = (at - t0) / span; f = Math.max(0, Math.min(1, f));
    const band = (Math.floor((at - t0) / 10) % 2) ? 0.88 : 1;
    const c = hsv(f * 0.78, 0.85, 0.95 * band);
    const shown = tau >= at ? 1 : 0.28;
    out[o] = c[0] * shown + base[0] * (1 - shown); out[o+1] = c[1] * shown + base[1] * (1 - shown); out[o+2] = c[2] * shown + base[2] * (1 - shown); return;
  }
  if (S.mode === 'rep') {
    const lo = S.sim.vmin + 200, hi = S.sim.rmax; let f = (rt - lo) / Math.max(1, hi - lo); f = Math.max(0, Math.min(1, f));
    const c = hsv(0.66 - f * 0.66, 0.8, 0.95); const shown = tau >= rt ? 1 : 0.35;
    out[o] = c[0] * shown + base[0] * (1 - shown); out[o+1] = c[1] * shown + base[1] * (1 - shown); out[o+2] = c[2] * shown + base[2] * (1 - shown); return;
  }
  const d = tau - at;
  let r, g, b;
  if (d < 0 || tau > rt + 60) { r = base[0]; g = base[1]; b = base[2]; }
  else if (d < 12) { const f = d / 12; r = 1; g = 1 - 0.25 * f; b = 0.75 - 0.6 * f; }            // wavefront
  else if (tau < rt - 30) { const f = Math.min(1, (d - 12) / 60); r = 1 - 0.1 * f; g = 0.72 - 0.32 * f; b = 0.15; } // plateau
  else { const f = Math.min(1, (tau - (rt - 30)) / 90); r = 0.9 + (base[0] - 0.9) * f; g = 0.4 + (base[1] - 0.4) * f; b = 0.15 + (base[2] - 0.15) * f; } // repolarising
  out[o] = r; out[o+1] = g; out[o+2] = b;
}
// atrial preferential pathways (asset kinds, Tretter et al. 2026): 1 Bachmann, 2 terminal crest, 3 precaval band,
// 4 slow pathway (vestibule / isthmus), 5 fast pathway (superior rim -> buttress), 6 posterior interatrial route, 8 pectinates
const FAST_CLS = { 1: 20, 2: 21, 3: 21, 4: 24, 5: 23, 6: 25, 8: 21 }, FAST_SIZE = { 8: 1.1, 6: 1.4 };
const CS_COL = { 1: [1, 0.55, 0.1], 2: [1, 0.85, 0.15], 3: [0.95, 0.25, 0.3], 4: [0.25, 0.55, 1], 5: [0.2, 0.85, 1], 6: [0.85, 0.35, 1], 7: [0.3, 0.95, 0.5], 8: [0.95, 0.55, 0.55], 9: [0.55, 0.75, 1], 10: [0.95, 0.25, 0.3], 20: [1, 0.9, 0.5], 21: [1, 0.8, 0.4], 22: [1, 1, 0.6], 23: [0.6, 1, 0.55], 24: [1, 0.6, 0.25], 25: [0.85, 0.75, 0.55] };

// ---------------------------------------------------------------- time mapping
function modelTimes(t) {
  // t: recording time (s). Returns model ventricular tau and atrial tau (ms).
  const TL = S.timeline; if (!TL || !S.sim) return { tv: 0, ta: 0, k: 0 };
  const vmin = S.sim.vmin;
  let k = -1; for (let i = 0; i < TL.onsets.length; i++) if (TL.onsets[i] - vmin / 1000 <= t) k = i;
  let tv;
  if (k < 0) tv = -1e4; else tv = (t - TL.onsets[k]) * 1000 + vmin;
  let ta = tv;
  if (TL.aOnsets) { // atrial activations on their own timeline (P waves: blocked, dissociated or variable PR)
    let j = -1; for (let i = 0; i < TL.aOnsets.length; i++) if (TL.aOnsets[i] <= t) j = i;
    ta = j < 0 ? -1e4 : (t - TL.aOnsets[j]) * 1000;
  } else if (S.sim.dissociated) { const rr = TL.atrialRR || 800; ta = ((t * 1000 + 10000 * rr) % rr); }
  return { tv, ta, k };
}

function updateColors(t) {
  const H = S.H, A = H.A, sim = S.sim; if (!sim) return;
  const { tv, ta } = modelTimes(t);
  const at = sim.at, rt = sim.rt, atA = sim.atAtr;
  const tmp = [0, 0, 0];
  const af = S.scen && S.scen.rhythm === 'af';
  if (af) { afMap(); if (S.showCS) updatePVRings(t); else if (G.pvr) G.pvr.n = 0; } else if (G.pvr) G.pvr.n = 0;
  const fl = S.timeline && S.timeline.flutter ? flutterMap() : null, flCL = fl ? S.timeline.flutter.cl : 0;
  if (fl && S.showCS) updateFlutterRing(t); else if (G.flr) G.flr.n = 0;
  const erW = S.sim && S.sim.erW;
  const nodeCol = (i, out, o) => {
    const atrial = A.typ[i] >= 4;
    if (atrial && fl) { flutterColor(t, fl[i], flCL, out, o); return; }
    if (atrial && af) { afColor(i, t, out, o); return; }
    if (atrial && atA) stateColor(ta, atA[i], atA[i] + 150, true, out, o);
    else stateColor(atrial ? ta : tv, at[i], rt[i], atrial, out, o);
    // early repolarisation: the phase-1 notch shows as a teal dip right after the upstroke in the J-wave patches
    if (!atrial && erW && erW[i] > 0 && S.mode === 'wave') { const d = tv - at[i];
      if (d > 8 && d < 80) { const f = erW[i] * Math.min(1, (d - 8) / 8) * Math.min(1, (80 - d) / 25);
        out[o] += (0.2 - out[o]) * f; out[o+1] += (0.85 - out[o+1]) * f; out[o+2] += (0.9 - out[o+2]) * f; } }
  };
  const sn = A.snode;
  for (let v = 0; v < G.nv; v++) {
    const i = sn[v];
    if (i < 0) { G.colM[3*v] = 0.5; G.colM[3*v+1] = 0.47; G.colM[3*v+2] = 0.48; continue; }
    nodeCol(i, G.colM, 3 * v);
  }
  gl.bindBuffer(gl.ARRAY_BUFFER, G.mesh.c); gl.bufferData(gl.ARRAY_BUFFER, G.colM, gl.DYNAMIC_DRAW);
  // conduction system
  const N = H.N;
  for (let q = 0; q < G.cs.n; q++) {
    const nd = G.cs.node[q], cl = G.cs.cls[q]; const base = CS_COL[cl] || [1, 1, 1];
    let a;
    if (nd >= 0) a = at[N + nd]; else { const i = -1 - nd; a = (atA ? atA[i] : at[i]); }
    const tau = (nd < 0 && (S.sim.dissociated)) ? ta : (nd < 0 ? ta : tv);
    let k = 0.28;
    if ((af || fl) && nd < 0) k = 0.28;
    else if (isFinite(a)) { const d = tau - a; if (d >= 0 && d < 25) k = 1.6 - d / 25 * 0.6; else if (d >= 25 && d < 200) k = 0.55; }
    if (cl === 1 && isFinite(a) && tau >= a - S.sim.avnDelay && tau < a) k = 0.9 + 0.5 * Math.sin(tau * 0.15) ** 2; // AV-nodal delay glow
    G.csCol[3*q] = Math.min(1, base[0] * k); G.csCol[3*q+1] = Math.min(1, base[1] * k); G.csCol[3*q+2] = Math.min(1, base[2] * k);
  }
  gl.bindBuffer(gl.ARRAY_BUFFER, G.cs.c); gl.bufferData(gl.ARRAY_BUFFER, G.csCol, gl.DYNAMIC_DRAW);
  if (S.clip) {
    for (let i = 0; i < N; i++) nodeCol(i, G.voxCol, 3 * i);
    gl.bindBuffer(gl.ARRAY_BUFFER, G.vox.c); gl.bufferData(gl.ARRAY_BUFFER, G.voxCol, gl.DYNAMIC_DRAW);
  }
  S.tv = tv; S.ta = ta;
}

function clipPlane() {
  // section through the long axis, facing the viewer (four-chamber-like cut)
  const c = cameraMats(); const v = norm(sub(c.eye, G.cam.target));
  const d = -dot(v, G.center) - S.clipOff;
  return [v[0], v[1], v[2], d];
}

function draw() {
  if (!gl) return;
  const C = cameraMats();
  gl.viewport(0, 0, cv3.width, cv3.height);
  gl.clearColor(0.075, 0.068, 0.058, 1); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
  gl.enable(gl.DEPTH_TEST);
  const clip = clipPlane();
  // points (conduction system, cut voxels, markers)
  gl.useProgram(progPts);
  gl.uniformMatrix4fv(gl.getUniformLocation(progPts, 'mvp'), false, C.MVP);
  gl.uniform1f(gl.getUniformLocation(progPts, 'scale'), C.h * C.dpr * 0.8 / 0.62);
  gl.uniform1f(gl.getUniformLocation(progPts, 'round'), 1);
  if (S.showCS) { attr(progPts, 'p', G.cs.p, 3); attr(progPts, 'c', G.cs.c, 3); attr(progPts, 's', G.cs.s, 1); gl.drawArrays(gl.POINTS, 0, S.showPurk ? G.cs.n : G.csMainN || G.cs.n); }
  if (S.clip) {
    // render only voxels in a slab at the cut plane
    if (!G.slabIdx || G.slabKey !== clip.join()) {
      const P = S.H.pos, idx = []; const w = S.H.A.hv * HE.K * 1.6;
      for (let i = 0; i < S.H.N; i++) { const s = clip[0]*P[3*i] + clip[1]*P[3*i+1] + clip[2]*P[3*i+2] + clip[3]; if (s <= 0 && s > -w) idx.push(i); }
      G.slabIdx = new Uint16Array(idx); G.slabKey = clip.join(); G.slabBuf = buf(G.slabIdx, gl.ELEMENT_ARRAY_BUFFER);
    }
    attr(progPts, 'p', G.vox.p, 3); attr(progPts, 'c', G.vox.c, 3); attr(progPts, 's', G.vox.s, 1);
    gl.uniform1f(gl.getUniformLocation(progPts, 'round'), 0);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, G.slabBuf); gl.drawElements(gl.POINTS, G.slabIdx.length, gl.UNSIGNED_SHORT, 0);
    gl.uniform1f(gl.getUniformLocation(progPts, 'round'), 1);
  }
  if (G.mark.n) { attr(progPts, 'p', G.mark.p, 3); attr(progPts, 'c', G.mark.c, 3); attr(progPts, 's', G.mark.s, 1); gl.disable(gl.DEPTH_TEST); gl.drawArrays(gl.POINTS, 0, G.mark.n); gl.enable(gl.DEPTH_TEST); }
  // heart surface
  gl.useProgram(progMesh);
  gl.uniformMatrix4fv(gl.getUniformLocation(progMesh, 'mvp'), false, C.MVP);
  gl.uniformMatrix4fv(gl.getUniformLocation(progMesh, 'mv'), false, C.V);
  gl.uniform4fv(gl.getUniformLocation(progMesh, 'clip'), clip);
  gl.uniform1f(gl.getUniformLocation(progMesh, 'useClip'), S.clip ? 1 : 0);
  const alpha = S.transp ? 0.32 : 1;
  gl.uniform1f(gl.getUniformLocation(progMesh, 'alpha'), alpha);
  attr(progMesh, 'p', G.mesh.p, 3); attr(progMesh, 'n', G.mesh.n, 3); attr(progMesh, 'c', G.mesh.c, 3);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, G.mesh.i);
  if (S.transp) { gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false); gl.enable(gl.CULL_FACE); gl.cullFace(gl.BACK); }
  else { gl.disable(gl.BLEND); gl.disable(gl.CULL_FACE); }
  gl.drawElements(gl.TRIANGLES, G.mesh.n_i, gl.UNSIGNED_SHORT, 0);
  gl.depthMask(true); gl.disable(gl.BLEND); gl.disable(gl.CULL_FACE);
  // circuit / trigger overlays drawn over the heart surface: flutter ring always visible, PV ostia rings only where facing
  if ((G.flr && G.flr.n) || (G.pvr && G.pvr.n)) {
    gl.useProgram(progPts);
    gl.uniformMatrix4fv(gl.getUniformLocation(progPts, 'mvp'), false, C.MVP);
    gl.uniform1f(gl.getUniformLocation(progPts, 'scale'), C.h * C.dpr * 0.8 / 0.62);
    gl.uniform1f(gl.getUniformLocation(progPts, 'round'), 1);
    if (G.flr && G.flr.n) { attr(progPts, 'p', G.flr.p, 3); attr(progPts, 'c', G.flr.c, 3); attr(progPts, 's', G.flr.s, 1); gl.disable(gl.DEPTH_TEST); gl.drawArrays(gl.POINTS, 0, G.flr.n); gl.enable(gl.DEPTH_TEST); }
    if (G.pvr && G.pvr.n) { attr(progPts, 'p', G.pvr.p, 3); attr(progPts, 'c', G.pvr.c, 3); attr(progPts, 's', G.pvr.s, 1); gl.drawArrays(gl.POINTS, 0, G.pvr.n); }
  }
  // labels
  const show = S.labels && S.showCS;
  const flOn = !!(S.timeline && S.timeline.flutter && S.flMap);
  G.labels.forEach(([t, p], k) => {
    if (typeof p === 'string') {
      if (p === 'er') p = S.sim && S.sim.erW ? erCentroid() : null;
      else if (p.startsWith('pv')) { const F = S.scen && S.scen.rhythm === 'af' && S.afMap; p = F ? F.sites[+p[2]].c : null; }
      else p = flOn ? (p === 'flAnn' ? S.flMap.annPos : S.flMap.ctiPos) : null;
    }
    const el = G.labelEls[k]; if (!show || !p) { el.style.display = 'none'; return; }
    const m = C.MVP; const x = m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12], y = m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13], w = m[3]*p[0]+m[7]*p[1]+m[11]*p[2]+m[15];
    el.style.display = 'block'; el.style.left = ((x / w * 0.5 + 0.5) * C.w) + 'px'; el.style.top = ((-y / w * 0.5 + 0.5) * C.h) + 'px';
  });
}

// ---------------------------------------------------------------- interaction
function bindControls() {
  let drag = null, moved = false;
  cv3.addEventListener('pointerdown', e => { drag = { x: e.clientX, y: e.clientY, b: e.button, sh: e.shiftKey }; moved = false; cv3.setPointerCapture(e.pointerId); });
  cv3.addEventListener('pointermove', e => {
    if (!drag) return; const dx = e.clientX - drag.x, dy = e.clientY - drag.y; if (Math.abs(dx) + Math.abs(dy) > 3) moved = true;
    drag.x = e.clientX; drag.y = e.clientY;
    if (drag.b === 2 || drag.sh) { const c = G.cam, s = c.dist * 0.0016; const r = [Math.cos(c.yaw), 0, -Math.sin(c.yaw)]; c.target[0] -= r[0] * dx * s; c.target[2] -= r[2] * dx * s; c.target[1] += dy * s; }
    else { G.cam.yaw -= dx * 0.008; G.cam.pitch = Math.max(-1.5, Math.min(1.5, G.cam.pitch + dy * 0.008)); }
  });
  cv3.addEventListener('pointerup', e => { if (drag && !moved && drag.b === 0) pick(e); drag = null; });
  cv3.addEventListener('contextmenu', e => e.preventDefault());
  cv3.addEventListener('wheel', e => { e.preventDefault(); G.cam.dist = Math.max(70, Math.min(600, G.cam.dist * Math.exp(e.deltaY * 0.001))); }, { passive: false });
  // pinch
  const tp = new Map(); let pd = 0;
  cv3.addEventListener('touchstart', e => { if (e.touches.length === 2) pd = Math.hypot(e.touches[0].clientX - e.touches[1].clientX, e.touches[0].clientY - e.touches[1].clientY); }, { passive: true });
  cv3.addEventListener('touchmove', e => { if (e.touches.length === 2) { const d = Math.hypot(e.touches[0].clientX - e.touches[1].clientX, e.touches[0].clientY - e.touches[1].clientY); if (pd) G.cam.dist = Math.max(70, Math.min(600, G.cam.dist * pd / d)); pd = d; } }, { passive: true });
}

function pick(e) {
  const C = cameraMats(); const r = cv3.getBoundingClientRect();
  const nx = (e.clientX - r.left) / r.width * 2 - 1, ny = -((e.clientY - r.top) / r.height * 2 - 1);
  const inv = M4.inv(C.MVP);
  const un = (x, y, z) => { const v = [inv[0]*x+inv[4]*y+inv[8]*z+inv[12], inv[1]*x+inv[5]*y+inv[9]*z+inv[13], inv[2]*x+inv[6]*y+inv[10]*z+inv[14]]; const w = inv[3]*x+inv[7]*y+inv[11]*z+inv[15]; return v.map(q => q / w); };
  const o = un(nx, ny, -1), f = un(nx, ny, 1); const d = norm(sub(f, o));
  const P = G.P, F = G.F; let best = Infinity, hit = null;
  const clip = clipPlane();
  for (let k = 0; k < F.length; k += 3) {
    const a = F[k] * 3, b = F[k+1] * 3, c = F[k+2] * 3;
    const e1 = [P[b]-P[a], P[b+1]-P[a+1], P[b+2]-P[a+2]], e2 = [P[c]-P[a], P[c+1]-P[a+1], P[c+2]-P[a+2]];
    const pv = cross(d, e2), det = dot(e1, pv); if (Math.abs(det) < 1e-9) continue;
    const tv = [o[0]-P[a], o[1]-P[a+1], o[2]-P[a+2]]; const u = dot(tv, pv) / det; if (u < 0 || u > 1) continue;
    const qv = cross(tv, e1); const v = dot(d, qv) / det; if (v < 0 || u + v > 1) continue;
    const t = dot(e2, qv) / det; if (t > 0 && t < best) { const hp = [o[0]+d[0]*t, o[1]+d[1]*t, o[2]+d[2]*t]; if (S.clip && dot(hp, clip) + clip[3] > 0) continue; best = t; hit = hp; }
  }
  if (!hit) return;
  // nearest myocardial node
  const H = S.H, A = H.A; let bi = -1, bd = Infinity;
  for (let i = 0; i < H.N; i++) { const dx = H.pos[3*i]-hit[0], dy = H.pos[3*i+1]-hit[1], dz = H.pos[3*i+2]-hit[2]; const q = dx*dx+dy*dy+dz*dz; if (q < bd) { bd = q; bi = i; } }
  if (bi < 0 || bd > 64) return;
  const atrial = A.typ[bi] >= 4;
  // clicking the placed ectopic site again removes it and restores the previous scenario
  if (S.ectopic) {
    const q = S.ectopic.node; const dd = Math.hypot(H.pos[3*bi]-H.pos[3*q], H.pos[3*bi+1]-H.pos[3*q+1], H.pos[3*bi+2]-H.pos[3*q+2]);
    if (dd < 10) {
      const prev = S.ectopic.prev, marks = S.ectopic.marks; S.ectopic = null;
      runScenario(prev, { keepTimeline: true, fromPick: true });
      setMarkers(marks || []);
      setStatus('Ectopic site removed.');
      return;
    }
  }
  const base = S.ectopic ? S.ectopic.prev : S.scen, baseMarks = S.ectopic ? S.ectopic.marks : (G.markList || []);
  const sc = Object.assign({}, S.scen, { rhythm: atrial ? 'atrial' : (S.scen.rhythm === 'vt' ? 'vt' : 'focal'), focus: [bi] });
  if (!atrial && sc.rhythm === 'focal') sc.hr = S.scen.hr || 75;
  setStatus(`${atrial ? 'Ectopic atrial focus' : (sc.rhythm === 'vt' ? 'VT exit site' : 'Ventricular focus (PVC-type)')} set at ${IP.SEGNAME[A.seg[bi]] || 'selected site'} — re-simulated.`);
  runScenario(sc, { keepTimeline: true, fromPick: true });
  S.ectopic = { node: bi, prev: base, marks: baseMarks };
  setMarkers([bi]);
}

function setMarkers(list, colors) {
  G.markList = list.slice(); const H = S.H; const p = [], c = [], s = [];
  list.slice(0, 10).forEach((i, k) => { p.push(H.pos[3*i], H.pos[3*i+1], H.pos[3*i+2]); const col = (colors && colors[k]) || [0.2, 1, 0.9]; c.push(...col); s.push(k === 0 ? 9 : 6); });
  gl.bindBuffer(gl.ARRAY_BUFFER, G.mark.p); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(p.length ? p : [0,0,0]), gl.DYNAMIC_DRAW);
  gl.bindBuffer(gl.ARRAY_BUFFER, G.mark.c); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(c.length ? c : [0,0,0]), gl.DYNAMIC_DRAW);
  gl.bindBuffer(gl.ARRAY_BUFFER, G.mark.s); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(s.length ? s : [0]), gl.DYNAMIC_DRAW);
  G.mark.n = list.length ? Math.min(10, list.length) : 0;
}

// ---------------------------------------------------------------- simulation driver
function calibrate() {
  const H = S.H;
  const r0 = HE.simulate(H, { avnDelay: 0 });
  S.prBase = r0.vmin;                 // P onset (sinus node, t=0) to QRS onset with zero nodal delay
  S.qtBase = (r0.rmax + 25) - r0.vmin; // model QT with default APD
  // gain: normal lead II R ≈ 1.0 mV
  let mx = 0; const L = r0.ecg.leads.II; for (let b = Math.floor(r0.vmin); b < r0.vmax + 10; b++) mx = Math.max(mx, Math.abs(L[b]));
  H.gain = 1.0 / (mx || 1);
}

function toEngine(sc) {
  const conducted = ['af', 'sinus', 'afl', 'wenck', 'mobitz2', 'avb2', 'pac'];
  const e = { rhythm: conducted.includes(sc.rhythm) ? 'sinus' : sc.rhythm, blocks: sc.blocks || {}, myoCV: sc.myoCV, focus: sc.focus };
  const pr = sc.pr || 160; e.avnDelay = Math.max(15, pr - S.prBase);
  if (sc.rhythm === 'atrial' && !(e.focus && e.focus.length)) e.focus = [sc.atrialFocus === 'lowRA' ? lowRAFocus() : S.H.A.sa];
  if (sc.rhythm === 'junctional') { e.rhythm = 'chb'; const his = S.H.N + 3; e.focus = [his]; }
  if (sc.rhythm === 'avnrt') e.vaDelay = sc.vaDelay;
  if (sc.rhythm === 'chb' && !(e.focus && e.focus.length)) e.focus = sc.escape === 'ventricular' ? [firstInSegments([22])] : [S.H.N + 3]; // escape focus
  const rr = 60000 / (sc.hr || 70);
  const qt = sc.qt || 400 * Math.sqrt(rr / 1000);
  e.repol = { apdV: Math.max(150, 270 + (qt - S.qtBase)) };
  // atrial APD shortens with rate: the Ta wave lasts ~310 ms in AV block at atrial rates near 75/min and ~240 ms in
  // sinus tachycardia at ~110/min, with its peak ~170 ms after the end of P (Bhardwaj et al. 2026, their ref. 27)
  if (!['af', 'afl'].includes(sc.rhythm)) { const ar = sc.atrialRate || sc.hr || 70; e.repol.apdA = Math.max(150, Math.min(260, 240 - 1.8 * (ar - 75))); }
  e.retro = sc.retro;
  if (sc.er) e.er = sc.er;
  return e;
}

function runScenario(sc, opt) {
  opt = opt || {};
  if (!opt.fromPick) S.ectopic = null;
  S.scen = sc;
  if (!S.meas) { S.orient = null; S.fitLag = 0; }
  HE.setOrientation(S.H, S.orient || null);
  const e = toEngine(sc);
  const t0 = performance.now();
  S.sim = HE.simulate(S.H, e);
  S.sim.avnDelay = e.avnDelay;
  // a conducted beat supplies the P-wave shape for rhythms whose own model beat has none (dissociated, escape)
  if (!S.simP || S.simPkey !== S.prBase) { S.simP = HE.simulate(S.H, { rhythm: 'sinus', blocks: {}, avnDelay: 60 }); S.simPkey = S.prBase; }
  if (['af', 'afl'].includes(S.scen.rhythm)) { // no organised P wave in the model ECG
    for (const k of LEADS) { const L = S.sim.ecg.leads[k]; for (let b = 0; b < S.sim.vmin - 5; b++) L[b] = 0.03 * Math.sin(b * 0.045 + k.length) * Math.sin(b * 0.017); }
  }
  S.flMap = null; S.afMap = null;
  if (!opt.keepTimeline || !S.timeline) buildTimeline();
  else if (!S.rec) buildTimeline();
  S.simMs = performance.now() - t0;
  refreshModelPanel(); drawStrip(); drawCompare(); renderFindings(); shareEKG();
}

// hand the current EKG to the Valdés-curve page (same tab, sessionStorage only; cleared when the tab closes):
// the measured median beats for an uploaded or sample EKG, otherwise one beat of the model ECG
function shareEKG() {
  const r4 = a => Array.from(a, v => Math.round(v * 1e4) / 1e4);
  let out;
  const m = S.meas;
  if (m && m.ok && m.med) {
    const L = {}; for (const k of LEADS) if (m.med[k]) L[k] = r4(m.med[k].sig);
    out = { kind: 'measured', label: S.sampleName ? 'Sample EKG: ' + S.sampleName : 'Uploaded EKG', fs: m.fs, on: m.on, off: m.off, hr: m.hr, qrs: m.qrs, nBeats: m.nBeats, pr: m.pr, qtc: m.qtc, L };
  } else if (S.sim && S.sim.ecg) {
    const sim = S.sim, a0 = Math.max(0, Math.round((sim.amin != null ? sim.amin : sim.vmin - 200) - 60)), a1 = Math.min(sim.T, Math.round(sim.rmax + 80));
    const L = {}; for (const k of LEADS) { const x = sim.ecg.leads[k]; if (x) L[k] = r4(x.slice(a0, a1)); }
    const d = DEMOS[$('#sel-demo').value];
    out = { kind: 'model', label: 'Model: ' + (d ? d.label : 'custom scenario'), fs: 1000, on: Math.round(sim.vmin) - a0, off: Math.round(sim.vmax) - a0, hr: (S.scen && S.scen.hr) || 70, qrs: sim.vmax - sim.vmin, nBeats: 1, pr: ['sinus', 'pac', 'wenck', 'mobitz2', 'avb2'].includes(S.scen && S.scen.rhythm) ? (S.scen.pr || 160) : null,
      qtc: (sim.rmax - sim.vmin) / Math.sqrt(60 / ((S.scen && S.scen.hr) || 70)), L };
  } else return;
  out.t = Date.now();
  try { sessionStorage.setItem('conductionsim-ekg', JSON.stringify(out)); } catch (e) { /* storage unavailable: page 2 shows a prompt */ }
  // the fitted model behind this EKG (engine scenario + heart orientation), for the CS lead page
  try { const e = toEngine(S.scen); delete e.focus;
    sessionStorage.setItem('conductionsim-model', JSON.stringify({ src: S.srcT || 0, label: out.label, rhythm: S.scen.rhythm, hr: S.scen.hr || (m && m.hr) || 70, e, orient: S.orient || null, t: out.t })); } catch (e) { /* storage unavailable */ }
}

function buildTimeline() {
  // ventricular beat onsets (time at which ventricular activation starts) and, where the atria run on their own
  // schedule, atrial activation times (SA firing) or a flutter circuit
  const sc = S.scen, dur = S.rec ? S.rec.duration : 10;
  const vmin = S.sim ? S.sim.vmin / 1000 : 0.2;
  let onsets = [], aOnsets = null, flutter = null;
  const rr = 60 / (sc.hr || 70);
  if (S.rec && S.meas && S.meas.ok && S.meas.beatTimes.length) {
    const m = S.meas, off = (m.pre - m.on) / m.fs;
    onsets = m.beatTimes.map(b => b - off - (S.fitLag || 0) / 1000);
    if (sc.rhythm === 'afl') flutter = { cl: 60000 / ((sc.flutter && sc.flutter.rate) || 300) };
    else if (sc.rhythm !== 'af' && m.pBeats && m.pBeats.length >= 2) {
      // P-wave peaks -> SA firing: the model P wave peaks ~(onset offset + 15 ms) after the SA node fires
      const pk = (m.atrial ? m.atrial.onOff : 22) / m.fs + 0.015 + 0.03;
      aOnsets = m.pBeats.map(p => p.t - pk).sort((x, y) => x - y);
    }
  } else {
    const pr0 = sc.pr || 160, rng = mulberry(7);
    const conducted = (aOn, pr) => onsets.push(aOn + vmin + (pr - pr0) / 1000);
    if (sc.rhythm === 'af') { let t = 0.25; while (t < dur) { onsets.push(t); t += rr * (0.65 + 0.7 * rng()); } }
    else if (sc.rhythm === 'afl') { // typical flutter, fixed conduction ratio
      const cl = sc.flutterCL || 220; flutter = { cl };
      if (sc.ratios) {   // variable AV conduction: each conducted wave is followed by 1–7 blocked ones (2:1 … 8:1)
        const R = sc.ratios, wsum = R.reduce((x, r) => x + r[1], 0); let next = 0;
        for (let k = 0, t = 0.1; t < dur; k++, t += cl / 1000) if (k === next) { onsets.push(t + vmin);
          let u = rng() * wsum, n = R[0][0]; for (const [r, w] of R) { if ((u -= w) <= 0) { n = r; break; } } next = k + n; }
      } else { const ratio = sc.ratio || 2; for (let k = 0, t = 0.1; t < dur; k++, t += cl / 1000) if (k % ratio === 0) onsets.push(t + vmin); }
    } else if (sc.rhythm === 'wenck' || sc.rhythm === 'mobitz2' || sc.rhythm === 'avb2') {
      const pp = 60 / (sc.atrialRate || 80); aOnsets = [];
      // Wenckebach 4:3 with decremental PR increments; Mobitz II 3:2 with fixed PR; 2:1 every other P
      const cyc = sc.rhythm === 'wenck' ? 4 : sc.rhythm === 'mobitz2' ? 3 : 2; const prs = sc.rhythm === 'wenck' ? [pr0, pr0 + 110, pr0 + 160] : [pr0, pr0];
      for (let k = 0, t = 0.1; t < dur; k++, t += pp) { aOnsets.push(t); const j = k % cyc; if (j < cyc - 1) conducted(t, prs[Math.min(j, prs.length - 1)]); }
    } else if (sc.rhythm === 'chb') {
      aOnsets = []; for (let t = 0.1; t < dur; t += 60 / (sc.atrialRate || 80)) aOnsets.push(t);
      for (let t = 0.35; t < dur; t += rr) onsets.push(t + vmin);
    } else if (sc.rhythm === 'vt' || sc.rhythm === 'focal' || sc.rhythm === 'junctional' || sc.rhythm === 'avnrt') { for (let t = vmin + 0.05; t < dur; t += rr) onsets.push(t); }
    else { aOnsets = []; for (let t = 0.05; t < dur; t += rr) { aOnsets.push(t); conducted(t, pr0); } }
  }
  S.timeline = { dur, onsets, aOnsets, flutter, atrialRR: sc.atrialRate ? 60000 / sc.atrialRate : 60000 / 72 };
  renderBeatTicks();
}
// Typical (counter-clockwise) atrial flutter: macro-reentry in the right atrium around the tricuspid annulus, routed
// along the drawn preferential pathways (Tretter et al. 2026). Seen from the ventricle (LAO) the wave crosses the roof
// in front of the superior caval vein along the precaval band, descends the pectinated lateral wall in front of the
// terminal crest (the crest itself acts as a line of conduction block in flutter), runs through the cavotricuspid
// isthmus and septal vestibule on the slow pathway (where conduction is slowest), and climbs the septum on the fast
// pathway back to the precaval band. Each limb's share of the cycle follows its length and conduction velocity;
// t = 0 is where the wave leaves the isthmus at the AV node end. The rest of the RA follows its nearest circuit point
// plus spread through working myocardium; the LA follows from Bachmann's bundle.
function flutterMap() {
  const TL = S.timeline; if (S.flMap && S.flMap.cl === TL.flutter.cl) return S.flMap.off;
  const H = S.H, A = H.A, N = H.N, cl = TL.flutter.cl, P = H.pos, sim = S.simP || S.sim, cv = HE.defaults().cv, CLs = HE.CL;
  const chain = {}, pec = new Set(), crest = new Set();
  for (let k = 0; k < A.fast.length; k += 3) { const a = A.fast[k], b = A.fast[k + 1], c = A.fast[k + 2];
    if (c === 8) { pec.add(a); pec.add(b); } else (chain[c] = chain[c] || [a]).push(b); }
  for (const i of chain[2] || []) crest.add(i);
  const d3 = (i, j) => Math.hypot(P[3*i] - P[3*j], P[3*i+1] - P[3*j+1], P[3*i+2] - P[3*j+2]);
  const isRA = i => A.typ[i] === 4 || A.typ[i] === 6;
  const shp = A.shp, key = new Map();
  for (let i = 0; i < N; i++) key.set((A.idx[3*i] * shp[1] + A.idx[3*i+1]) * shp[2] + A.idx[3*i+2], i);
  const nb = (i, fn) => { const a = A.idx[3*i], b = A.idx[3*i+1], c = A.idx[3*i+2];
    for (let da = -1; da <= 1; da++) for (let db = -1; db <= 1; db++) for (let dc = -1; dc <= 1; dc++) {
      if (!da && !db && !dc) continue; const j = key.get(((a + da) * shp[1] + b + db) * shp[2] + c + dc); if (j !== undefined) fn(j, Math.hypot(da, db, dc) * A.hv * HE.K); } };
  const mkHeap = () => { const h = [];
    return { get size() { return h.length; },
      push(d, i) { h.push([d, i]); let k = h.length - 1; while (k) { const p = (k - 1) >> 1; if (h[p][0] <= h[k][0]) break; [h[p], h[k]] = [h[k], h[p]]; k = p; } },
      pop() { const top = h[0], last = h.pop(); if (h.length) { h[0] = last; let k = 0; for (;;) { const l = 2 * k + 1, r = l + 1; let m = k; if (l < h.length && h[l][0] < h[m][0]) m = l; if (r < h.length && h[r][0] < h[m][0]) m = r; if (m === k) break; [h[m], h[k]] = [h[k], h[m]]; k = m; } } return top; } }; };
  // lateral leg: down the pectinated wall ~5 mm in front of the terminal crest (the crest acts as a line of block in
  // flutter). Each crest point is moved toward the pectinate muscles that branch from it, snapped to the nearest RA
  // voxel, and consecutive points are joined by the shortest route over the wall; the leg rejoins the crest at its ends.
  const lateralLeg = () => {
    const cr = chain[2] || []; if (cr.length < 3 || !pec.size) return cr;
    const pc = [0, 0, 0]; let np = 0; for (const i of pec) { pc[0] += P[3*i]; pc[1] += P[3*i+1]; pc[2] += P[3*i+2]; np++; }
    const ra = []; for (let i = 0; i < N; i++) if (isRA(i)) ra.push(i);
    const L = [0]; for (let k = 1; k < cr.length; k++) L.push(L[k - 1] + d3(cr[k], cr[k - 1])); const Lt = L[L.length - 1];
    const snaps = [];
    cr.forEach((c, k) => {
      const t = [P[3*cr[Math.min(cr.length - 1, k + 1)]] - P[3*cr[Math.max(0, k - 1)]], P[3*cr[Math.min(cr.length - 1, k + 1)]+1] - P[3*cr[Math.max(0, k - 1)]+1], P[3*cr[Math.min(cr.length - 1, k + 1)]+2] - P[3*cr[Math.max(0, k - 1)]+2]];
      const tl = Math.hypot(...t) || 1; t[0] /= tl; t[1] /= tl; t[2] /= tl;
      // direction from the crest point toward the pectinate muscles, perpendicular to the crest
      let v = [pc[0] / np - P[3*c], pc[1] / np - P[3*c+1], pc[2] / np - P[3*c+2]]; const dt = v[0] * t[0] + v[1] * t[1] + v[2] * t[2];
      v = [v[0] - dt * t[0], v[1] - dt * t[1], v[2] - dt * t[2]]; const vl = Math.hypot(...v) || 1;
      const w = Math.min(1, L[k] / 6, (Lt - L[k]) / 6), q = [P[3*c] + v[0] / vl * 5 * w, P[3*c+1] + v[1] / vl * 5 * w, P[3*c+2] + v[2] / vl * 5 * w];
      let best = c, bd = Infinity; for (const i of ra) { const d = (P[3*i] - q[0]) ** 2 + (P[3*i+1] - q[1]) ** 2 + (P[3*i+2] - q[2]) ** 2; if (d < bd) { bd = d; best = i; } }
      if (snaps[snaps.length - 1] !== best) snaps.push(best);
    });
    const out = [snaps[0]];
    for (let w = 1; w < snaps.length; w++) {
      const s0 = snaps[w - 1], t0 = snaps[w], dist = new Map([[s0, 0]]), prev = new Map(), hp = mkHeap(); hp.push(0, s0);
      while (hp.size) { const [d, i] = hp.pop(); if (i === t0) break; if (d > dist.get(i)) continue;
        nb(i, (j, l) => { if (!isRA(j)) return; const nd = d + l; if (nd < (dist.has(j) ? dist.get(j) : Infinity)) { dist.set(j, nd); prev.set(j, i); hp.push(nd, j); } }); }
      if (!prev.has(t0)) return cr;
      const seg = []; for (let x = t0; x !== s0; x = prev.get(x)) seg.push(x); out.push(...seg.reverse());
    }
    return out;
  };
  const lat = lateralLeg(), latSet = new Set(lat);
  // limbs in circuit order, each oriented to start where the previous one ended
  const limbs = [[5, CLs.FP], [3, CLs.CT], ['lat', CLs.PCT], [4, CLs.SP]];
  const path = [], pv = [];
  for (const [kind, c] of limbs) {
    let l = (kind === 'lat' ? lat : chain[kind] || []).slice(); if (!l.length) continue;
    if (path.length && d3(l[l.length - 1], path[path.length - 1]) < d3(l[0], path[path.length - 1])) l.reverse();
    // fast pathway starts at the AV-node end (its septal, inferior end)
    if (!path.length && P[3*l[0]+1] > P[3*l[l.length-1]+1]) l.reverse();
    for (const i of l) { if (path.length && path[path.length - 1] === i) continue; path.push(i); pv.push(kind === 'lat' ? cv[pec.has(i) ? CLs.PCT : CLs.AM] : cv[c]); }
  }
  const off = new Float32Array(N).fill(NaN);
  if (path.length < 4) { S.flMap = { cl, off: off.fill(0), ring: null }; return S.flMap.off; }
  // time along the closed loop: length / velocity per step, scaled to the cycle length
  const nP = path.length, step = [];
  let tot = 0; for (let k = 0; k < nP; k++) { const j = (k + 1) % nP, s = d3(path[k], path[j]) / Math.min(pv[k], pv[j]); step.push(s); tot += s; }
  const tP = [0]; for (let k = 1; k < nP; k++) tP.push(tP[k - 1] + step[k - 1] / tot * cl);
  // rest of the RA (and septum): nearest circuit point by path length, plus spread at working-myocardium speed
  const dist = new Float32Array(N).fill(Infinity), src = new Int32Array(N).fill(-1), heap = mkHeap();
  path.forEach((i, k) => { off[i] = tP[k]; dist[i] = 0; src[i] = k; heap.push(0, i); });
  while (heap.size) { const [d, i] = heap.pop(); if (d > dist[i]) continue;
    nb(i, (j, l) => { if (!isRA(j)) return; const nd = d + l; if (nd < dist[j]) { dist[j] = nd; src[j] = src[i]; heap.push(nd, j); } }); }
  const vAM = cv[CLs.AM];
  for (let i = 0; i < N; i++) if (isRA(i) && isNaN(off[i])) off[i] = isFinite(dist[i]) ? tP[src[i]] + dist[i] / vAM : 0;
  // left atrium: from the RA end of Bachmann's bundle, keeping the sinus-rhythm spread pattern of the LA
  const bb = chain[1] || [];
  let b0 = bb.length ? bb.reduce((m, i) => (isRA(i) && (!isRA(m) || dist[i] < dist[m]) ? i : m), bb[0]) : path[0];
  if (!isFinite(off[b0])) b0 = path[0];
  for (let i = 0; i < N; i++) if (A.typ[i] >= 4 && isNaN(off[i])) off[i] = off[b0] + (isFinite(sim.at[i]) && isFinite(sim.at[b0]) ? Math.max(5, sim.at[i] - sim.at[b0]) : 40);
  // overlay: the loop smoothed and resampled evenly by arc length
  const raw = path.map(i => [P[3*i], P[3*i+1], P[3*i+2]]);
  let sm = raw; for (let pass = 0; pass < 3; pass++) sm = sm.map((_, k) => { const q = [0, 0, 0]; for (let d = -2; d <= 2; d++) { const r = sm[(k + d + nP) % nP]; q[0] += r[0]; q[1] += r[1]; q[2] += r[2]; } return q.map(v => v / 5); });
  const arc = [0]; for (let k = 1; k <= nP; k++) { const a = sm[k - 1], b = sm[k % nP]; arc.push(arc[k - 1] + Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2])); }
  const tAll = tP.concat([cl]), NPt = 110, pts = [], ptsT = [];
  for (let m = 0, k = 0; m < NPt; m++) { const target = m * arc[nP] / NPt; while (k < nP - 1 && arc[k + 1] < target) k++;
    const u = (target - arc[k]) / Math.max(1e-9, arc[k + 1] - arc[k]), a = sm[k], b = sm[(k + 1) % nP];
    pts.push([a[0] + (b[0] - a[0]) * u, a[1] + (b[1] - a[1]) * u, a[2] + (b[2] - a[2]) * u]); ptsT.push(tAll[k] + (tAll[k + 1] - tAll[k]) * u); }
  const cen = l => { const c = [0, 0, 0]; for (const q of l) { c[0] += q[0]; c[1] += q[1]; c[2] += q[2]; } return c.map(v => v / Math.max(1, l.length)); };
  const sp = chain[4] || [], cti = sp.length ? [P[3*sp[Math.floor(sp.length * 0.2)]], P[3*sp[Math.floor(sp.length * 0.2)]+1], P[3*sp[Math.floor(sp.length * 0.2)]+2]] : null;
  S.flMap = { cl, off, ring: pts, ringT: ptsT, path, lat: latSet, annPos: cen(raw), ctiPos: cti }; return off;
}
// colour for an atrial node in flutter: a narrow wavefront with an excitable gap behind it, or a phase map
function flutterColor(t, offI, cl, out, o) {
  const ph = ((t * 1000 - offI) % cl + cl) % cl;
  if (S.mode === 'act') { const c = hsv((offI % cl) / cl * 0.85, 0.85, 0.95); const lit = ph < 18 ? 1.25 : 1; out[o] = Math.min(1, c[0] * lit); out[o+1] = Math.min(1, c[1] * lit); out[o+2] = Math.min(1, c[2] * lit); return; }
  stateColor(ph, 0, Math.max(60, cl * 0.38), true, out, o);
}
function updateFlutterRing(t) {
  const F = S.flMap; if (!F || !F.ring) { if (G.flr) G.flr.n = 0; return; }
  const n = F.ring.length, p = new Float32Array(n * 3), c = new Float32Array(n * 3), sz = new Float32Array(n);
  F.ring.forEach((q, k) => { p[3*k] = q[0]; p[3*k+1] = q[1]; p[3*k+2] = q[2];
    const age = ((t * 1000 - F.ringT[k]) % F.cl + F.cl) % F.cl, f = Math.exp(-age / (F.cl * 0.2));
    c[3*k] = 0.3 + 0.7 * f; c[3*k+1] = 0.5 + 0.5 * f; c[3*k+2] = 1; sz[k] = 0.6 + 1.3 * f; });
  if (!G.flr) G.flr = { p: buf(p), c: buf(c), s: buf(sz), n };
  else { for (const [b, d] of [[G.flr.p, p], [G.flr.c, c], [G.flr.s, sz]]) { gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, d, gl.DYNAMIC_DRAW); } G.flr.n = n; }
}
// ---------------------------------------------------------------- atrial fibrillation
// Pulmonary-vein-driven AF. Rapid repetitive firing from the myocardial sleeves of the pulmonary veins
// (90–96% of paroxysms, about half from the left superior PV; Cronin 2004) propagates as fibrillatory
// conduction through remodelled atria: slow, patchy conduction at the venoatrial junctions where sleeve fibres
// change orientation abruptly (Calkins/Ho, ch. 1), short and heterogeneous refractoriness (shortest in the PV
// sleeves and posterior LA, longer in the RA), and scattered fibrotic patches in the posterior wall.
// Ostium positions were located on the mesh and checked against MRI/CT data: RSPV–LSPV 54 mm, RIPV–LIPV
// 55 mm, superior–inferior on each side 9–13 mm apart (Kato 2003). Event-driven simulation on the atrial voxel graph.
const PV_SITES = [   // model-mm (×K for engine mm): stub centre on the LA surface; rate = mean firing cycle (ms); duty = share of time active
  { name: 'LSPV', p: [28.6, 7.5, -21.7], cl: 125, duty: 0.75, w: 0.5 },
  { name: 'LIPV', p: [30.3, -1.5, -21.3], cl: 185, duty: 0.35, w: 0.15 },
  { name: 'RSPV', p: [-5.2, 5.1, -33.4], cl: 145, duty: 0.5, w: 0.25 },
  { name: 'RIPV', p: [-4.4, -6.0, -32.2], cl: 200, duty: 0.3, w: 0.1 }
];
function afSimulate(durMs, o) {
  o = Object.assign({ duty: 0.85, jit: 0.8, clS: 1, eN: 30, cN: 0.4, sm: 3, rMin: 0.82, rTau: 70, slowA: 0.9, slowTau: 35, la: 150, ra: 185, fib: 0.35, seed: 20031 }, o || {});
  const H = S.H, A = H.A, N = H.N, P = H.pos, K = HE.K, rng = mulberry(o.seed);
  const isA = i => i < N && A.typ[i] >= 4;
  const atr = []; for (let i = 0; i < N; i++) if (isA(i)) atr.push(i);
  // PV ostia: atrial nodes near each stub; antral zone = within 14 mm
  const sites = PV_SITES.map(sv => {
    const q = sv.p.map(v => v * K); let best = -1, bd = Infinity;
    for (const i of atr) { const d = (P[3*i] - q[0]) ** 2 + (P[3*i+1] - q[1]) ** 2 + (P[3*i+2] - q[2]) ** 2; if (d < bd && A.typ[i] === 5) { bd = d; best = i; } }
    const c = [P[3*best], P[3*best+1], P[3*best+2]], src = [], antrum = [];
    for (const i of atr) { const d = Math.hypot(P[3*i] - c[0], P[3*i+1] - c[1], P[3*i+2] - c[2]); if (d < 5) src.push(i); if (d < 14) antrum.push(i); }
    return Object.assign({}, sv, { node: best, c, src, antrum });
  });
  let laC = [0, 0, 0], nla = 0; for (const i of atr) if (A.typ[i] === 5) { laC[0] += P[3*i]; laC[1] += P[3*i+1]; laC[2] += P[3*i+2]; nla++; } laC = laC.map(v => v / nla);
  const pvDist = new Float32Array(N).fill(1e9);
  for (const st of sites) for (const i of atr) pvDist[i] = Math.min(pvDist[i], Math.hypot(P[3*i] - st.c[0], P[3*i+1] - st.c[1], P[3*i+2] - st.c[2]));
  // smooth random field for heterogeneity
  const field = () => { let f = new Float32Array(N); for (const i of atr) f[i] = rng() * 2 - 1;
    for (let it = 0; it < o.sm; it++) { const g = new Float32Array(N); for (const i of atr) { let s = f[i], c = 1; for (let e = H.deg[i]; e < H.deg[i + 1]; e++) { const j = H.eto[e]; if (isA(j)) { s += f[j]; c++; } } g[i] = s / c; } f = g; }
    let m = 0; for (const i of atr) m = Math.max(m, Math.abs(f[i])); for (const i of atr) f[i] /= m || 1; return f; };
  const fE = field(), fC = field(), fF = field();
  const erp = new Float32Array(N), cvf = new Float32Array(N).fill(1), dead = new Uint8Array(N);
  for (const i of atr) {
    const la = A.typ[i] !== 4, post = la && (P[3*i+2] - laC[2]) < -4;
    let e = la ? o.la : o.ra;                                   // AF-remodelled ERP: LA shorter than RA
    if (pvDist[i] < 14) e -= 30 * (1 - pvDist[i] / 14);      // PV sleeves / antra shortest
    erp[i] = e + o.eN * fE[i];
    cvf[i] = Math.max(0.3, 1 - o.cN / 2 + o.cN * (fC[i] * 0.5 + 0.5));
    if (pvDist[i] < 12 && pvDist[i] > 4) cvf[i] *= 0.45;     // slow, anisotropic venoatrial junction
    if ((post && fF[i] > o.fib) || (la && fF[i] > o.fib + 0.35)) dead[i] = 1;   // patchy fibrosis, mostly posterior LA
  }
  const CVc = { [HE.CL.AM]: 0.8, [HE.CL.BB]: 1.5, [HE.CL.CT]: 1.1 };
  // event-driven propagation with refractoriness and CV restitution
  const warm = 1500, T = durMs + warm;
  const curE = Float32Array.from(erp), last = new Float64Array(N).fill(-1e9), pend = new Float64Array(N).fill(Infinity), acts = atr.map(() => []);
  const slot = new Int32Array(N).fill(-1); atr.forEach((i, k) => { slot[i] = k; });
  let hs = 0, ht = new Float64Array(1 << 16), hn = new Int32Array(1 << 16);
  const push = (t, i) => { if (hs >= ht.length) { const t2 = new Float64Array(ht.length * 2), n2 = new Int32Array(ht.length * 2); t2.set(ht); n2.set(hn); ht = t2; hn = n2; }
    let k = hs++; while (k) { const p = (k - 1) >> 1; if (ht[p] <= t) break; ht[k] = ht[p]; hn[k] = hn[p]; k = p; } ht[k] = t; hn[k] = i; };
  const pop = () => { const t = ht[0], i = hn[0]; const lt = ht[--hs], li = hn[hs]; let k = 0;
    for (;;) { let c = 2 * k + 1; if (c >= hs) break; if (c + 1 < hs && ht[c + 1] < ht[c]) c++; if (ht[c] >= lt) break; ht[k] = ht[c]; hn[k] = hn[c]; k = c; }
    ht[k] = lt; hn[k] = li; return [t, i]; };
  // PV firing trains: each vein fires in bursts of rapid, jittered activity; the LSPV is the dominant source and
  // keeps firing whenever the others are quiet, so the fibrillation is sustained throughout the strip
  const fires = [], activeAt = sites.map(() => []);
  const duty = st => o.duty != null ? o.duty : st.duty;
  sites.forEach((st, si) => { let t = rng() * 300, on = si === 0 ? true : rng() < duty(st);
    while (t < T) { const end = t + 500 + rng() * 2000; activeAt[si].push([t, end, on]); t = end; on = rng() < duty(st); } });
  const isOn = (si, t) => activeAt[si].some(([a, b, on]) => on && t >= a && t < b);
  sites.forEach((st, si) => { let t = rng() * st.cl;
    while (t < T) { const anyOther = sites.some((_, k) => k !== si && isOn(k, t));
      if (isOn(si, t) || (si === 0 && !anyOther)) fires.push([t, si]);
      t += st.cl * o.clS * (1 - o.jit / 2 + o.jit * rng()); } });
  for (const [t, si] of fires) for (const i of sites[si].src) push(t + rng() * 4, i);
  const fired = sites.map(() => []); for (const [t, si] of fires) if (t >= warm) fired[si].push(t - warm);
  while (hs) {
    const [t, i] = pop(); if (t > T) break;
    if (dead[i] || t - last[i] < curE[i]) continue;
    const di = t - last[i] - curE[i]; last[i] = t; pend[i] = Infinity;
    curE[i] = erp[i] * (o.rMin + (1 - o.rMin) * (1 - Math.exp(-Math.max(0, di) / o.rTau)));   // APD/ERP restitution
    if (t >= warm) acts[slot[i]].push(t - warm);
    const slow = 1 + o.slowA * Math.exp(-Math.max(0, di) / o.slowTau);   // restitution: early re-excitation conducts slowly
    for (let e = H.deg[i]; e < H.deg[i + 1]; e++) {
      const j = H.eto[e]; if (!isA(j) || dead[j]) continue;
      const v = (CVc[H.ecl[e]] || 0.8) * Math.sqrt(cvf[i] * cvf[j]);
      const ta = t + H.elen[e] / v * slow;
      if (ta - last[j] < curE[j]) continue;                   // still refractory on arrival
      if (ta >= pend[j] && ta < pend[j] + curE[j]) continue;  // an earlier wave will get there first
      if (ta < pend[j]) pend[j] = ta;
      push(ta, j);
    }
  }
  const actsBy = new Array(N); atr.forEach((i, k) => { actsBy[i] = Float32Array.from(acts[k]); });
  return { dur: durMs, acts: actsBy, erp, dead, sites, fired };
}
function afMap() {
  const TL = S.timeline, dur = Math.round((TL ? TL.dur : 10) * 1000);
  if (S.afMap && S.afMap.dur === dur) return S.afMap;
  const t0 = performance.now(); S.afMap = afSimulate(dur); S.afMap.ms = performance.now() - t0; return S.afMap;
}
function lastBefore(arr, t) { let lo = 0, hi = arr.length - 1, r = -1; while (lo <= hi) { const m = (lo + hi) >> 1; if (arr[m] <= t) { r = m; lo = m + 1; } else hi = m - 1; } return r < 0 ? -1e9 : arr[r]; }
function afColor(i, t, out, o) {
  const F = S.afMap; const tm = t * 1000;
  if (F.dead[i]) { out[o] = REST_A[0] * 0.7; out[o+1] = REST_A[1] * 0.7; out[o+2] = REST_A[2] * 0.7; return; }
  const a = F.acts[i]; const tl = a ? lastBefore(a, tm) : -1e9, ph = tm - tl;
  if (S.mode === 'act') { if (ph > 400) { out[o] = REST_A[0]; out[o+1] = REST_A[1]; out[o+2] = REST_A[2]; return; }
    const c = hsv(Math.min(1, ph / 220) * 0.75, 0.85, 0.95); out[o] = c[0]; out[o+1] = c[1]; out[o+2] = c[2]; return; }
  stateColor(ph, 0, Math.max(40, F.erp[i] * 0.3), true, out, o);
}
// centre of the J-wave patches on the epicardial surface (for the label), cached per simulation
function erCentroid() {
  const sim = S.sim; if (sim._erC !== undefined) return sim._erC;
  const H = S.H, A = H.A, w = sim.erW; let c = [0, 0, 0], tot = 0;
  for (let v = 0; v < G.nv; v++) { const i = A.snode[v]; if (i < 0 || !(w[i] > 0.4)) continue; c[0] += G.P[3*v]; c[1] += G.P[3*v+1]; c[2] += G.P[3*v+2]; tot++; }
  if (!tot) return (sim._erC = null);
  c = c.map(x => x / tot); let best = 0, bd = Infinity;
  for (let v = 0; v < G.nv; v++) { const i = A.snode[v]; if (i < 0 || !(w[i] > 0.4)) continue; const d = (G.P[3*v] - c[0]) ** 2 + (G.P[3*v+1] - c[1]) ** 2 + (G.P[3*v+2] - c[2]) ** 2; if (d < bd) { bd = d; best = v; } }
  return (sim._erC = [G.P[3*best], G.P[3*best+1], G.P[3*best+2]]);
}
// triangles of the surface mesh with a vertex within r mm of c
function trianglesNear(c, r) {
  const P = G.P, F = G.F, out = [], r2 = r * r;
  for (let f = 0; f < F.length; f += 3) for (let k = 0; k < 3; k++) { const v = F[f + k];
    if ((P[3*v] - c[0]) ** 2 + (P[3*v+1] - c[1]) ** 2 + (P[3*v+2] - c[2]) ** 2 < r2) { out.push(f); break; } }
  return out;
}
// cast a ray through q along direction d (both ways) and return the hit on the surface closest to q, nudged 0.5 mm along d
function projectOnSurface(q, d, tris) {
  const P = G.P, F = G.F; let bestT = Infinity, hit = null;
  for (const f of tris) {
    const a = F[f], b = F[f + 1], c = F[f + 2];
    const e1 = [P[3*b] - P[3*a], P[3*b+1] - P[3*a+1], P[3*b+2] - P[3*a+2]], e2 = [P[3*c] - P[3*a], P[3*c+1] - P[3*a+1], P[3*c+2] - P[3*a+2]];
    const h = cross(d, e2), det = dot(e1, h); if (Math.abs(det) < 1e-9) continue;
    const sv = [q[0] - P[3*a], q[1] - P[3*a+1], q[2] - P[3*a+2]], u = dot(sv, h) / det; if (u < 0 || u > 1) continue;
    const qv = cross(sv, e1), v = dot(d, qv) / det; if (v < 0 || u + v > 1) continue;
    const t = dot(e2, qv) / det; if (Math.abs(t) < Math.abs(bestT)) { bestT = t; hit = t; }
  }
  if (hit === null) return q;
  return [q[0] + d[0] * (hit + 0.5), q[1] + d[1] * (hit + 0.5), q[2] + d[2] * (hit + 0.5)];
}
// first intersection (smallest positive t) of the ray o + t*d with the given surface triangles
function firstHit(o, d, tris) {
  const P = G.P, F = G.F; let best = null;
  for (const f of tris) {
    const a = F[f], b = F[f + 1], c = F[f + 2];
    const e1 = [P[3*b] - P[3*a], P[3*b+1] - P[3*a+1], P[3*b+2] - P[3*a+2]], e2 = [P[3*c] - P[3*a], P[3*c+1] - P[3*a+1], P[3*c+2] - P[3*a+2]];
    const h = cross(d, e2), det = dot(e1, h); if (Math.abs(det) < 1e-9) continue;
    const sv = [o[0] - P[3*a], o[1] - P[3*a+1], o[2] - P[3*a+2]], u = dot(sv, h) / det; if (u < 0 || u > 1) continue;
    const qv = cross(sv, e1), v = dot(d, qv) / det; if (v < 0 || u + v > 1) continue;
    const t = dot(e2, qv) / det; if (t > 0 && (best === null || t < best)) best = t;
  }
  return best;
}
// PV ostia overlay: small oblong rings (SI > AP, Kato 2003) that brighten when the vein fires
function updatePVRings(t) {
  const F = S.afMap; if (!F) { if (G.pvr) G.pvr.n = 0; return; }
  if (!F.ring) { const pts = [], who = [];
    let laC = [0, 0, 0], n = 0; const H = S.H; for (let i = 0; i < H.N; i++) if (H.A.typ[i] === 5) { laC[0] += H.pos[3*i]; laC[1] += H.pos[3*i+1]; laC[2] += H.pos[3*i+2]; n++; } laC = laC.map(v => v / n);
    // each ostium: axis = mean surface normal around the vein stub; ring radius = just outside the stub's edge,
    // found by sweeping rays down the axis; rays come from outside, so the ring lands on the atrial wall around the vein
    const K = HE.K, cen = F.sites.map(st => { const q = PV_SITES.find(v => v.name === st.name).p.map(v => v * K); return q; });
    F.sites.forEach((st, si) => {
      const c0 = cen[si], P = G.P, Nn = G.Nrm; let nn = [0, 0, 0];
      for (let v = 0; v < G.nv; v++) if ((P[3*v] - c0[0]) ** 2 + (P[3*v+1] - c0[1]) ** 2 + (P[3*v+2] - c0[2]) ** 2 < 144) { nn[0] += Nn[3*v]; nn[1] += Nn[3*v+1]; nn[2] += Nn[3*v+2]; }
      let l = Math.hypot(...nn); if (!l) { nn = [c0[0] - laC[0], c0[1] - laC[1], c0[2] - laC[2]]; l = Math.hypot(...nn); } nn = nn.map(v => v / l);
      let up = [0, 1, 0]; const d = dot(up, nn); up = up.map((v, k) => v - d * nn[k]); const lu = Math.hypot(...up); up = up.map(v => v / lu);
      const ap = cross(nn, up), tris = trianglesNear(c0, 28), down = nn.map(v => -v);
      // re-centre on the stub: grid of rays, keep those that hit well above the surrounding wall, take their centroid
      { const hs = []; for (let gx = -10; gx <= 10; gx += 1) for (let gy = -10; gy <= 10; gy += 1) { if (gx * gx + gy * gy > 100) continue;
          const q = [c0[0] + up[0] * gy + ap[0] * gx, c0[1] + up[1] * gy + ap[1] * gx, c0[2] + up[2] * gy + ap[2] * gx];
          const t = firstHit([q[0] + nn[0] * 30, q[1] + nn[1] * 30, q[2] + nn[2] * 30], down, tris); if (t != null) hs.push([gx, gy, 30 - t]); }
        const ring = hs.filter(h => h[0] * h[0] + h[1] * h[1] > 64).map(h => h[2]).sort((x, y) => x - y), wall = ring.length ? ring[ring.length >> 1] : 0;
        const st_ = hs.filter(h => h[2] > wall + 2); if (st_.length >= 4) { let mx = 0, my = 0; for (const h of st_) { mx += h[0]; my += h[1]; } mx /= st_.length; my /= st_.length;
          for (let k = 0; k < 3; k++) c0[k] += up[k] * my + ap[k] * mx; } }
      const hitAt = (r1, r2, a) => { const q = [c0[0] + up[0] * r1 * Math.sin(a) + ap[0] * r2 * Math.cos(a), c0[1] + up[1] * r1 * Math.sin(a) + ap[1] * r2 * Math.cos(a), c0[2] + up[2] * r1 * Math.sin(a) + ap[2] * r2 * Math.cos(a)];
        const o = [q[0] + nn[0] * 30, q[1] + nn[1] * 30, q[2] + nn[2] * 30], t = firstHit(o, down, tris); return t == null ? null : [o[0] - nn[0] * (t - 0.5), o[1] - nn[1] * (t - 0.5), o[2] - nn[2] * (t - 0.5), 30 - t]; };
      // height profile vs radius -> edge of the stub (steepest drop)
      const prof = []; for (let r = 1.5; r <= 12; r += 0.5) { let h = 0, m = 0; for (let k = 0; k < 12; k++) { const x = hitAt(r, r, k / 12 * 2 * Math.PI); if (x) { h += x[3]; m++; } } prof.push([r, m ? h / m : -99]); }
      let edge = 4, drop = -1; for (let k = 1; k < prof.length; k++) { const dd = prof[k - 1][1] - prof[k][1]; if (dd > drop) { drop = dd; edge = prof[k][0]; } }
      let R = edge + 1.2;
      const nearest = Math.min(...cen.filter((_, k) => k !== si).map(q => Math.hypot(q[0] - c0[0], q[1] - c0[1], q[2] - c0[2])));
      R = Math.max(3, Math.min(R, (nearest / 2 - 0.4) / 1.12));
      for (let k = 0; k < 36; k++) { const x = hitAt(R * 1.12, R * 0.9, k / 36 * 2 * Math.PI); if (x) { pts.push([x[0], x[1], x[2]]); who.push(si); } }
      st.ringR = R;
    });
    F.ring = pts; F.ringWho = who; }
  const n = F.ring.length, p = new Float32Array(n * 3), c = new Float32Array(n * 3), sz = new Float32Array(n), tm = t * 1000;
  const glow = F.sites.map((_, si) => { const tl = lastBefore(F.fired[si], tm); return Math.exp(-(tm - tl) / 60); });
  F.ring.forEach((q, k) => { const f = glow[F.ringWho[k]]; p[3*k] = q[0]; p[3*k+1] = q[1]; p[3*k+2] = q[2];
    c[3*k] = 0.5 + 0.5 * f; c[3*k+1] = 0.7 + 0.3 * f; c[3*k+2] = 0.95; sz[k] = 1.0 + 0.8 * f; });
  if (!G.pvr) G.pvr = { p: buf(p), c: buf(c), s: buf(sz), n };
  else { for (const [b, d] of [[G.pvr.p, p], [G.pvr.c, c], [G.pvr.s, sz]]) { gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, d, gl.DYNAMIC_DRAW); } G.pvr.n = n; }
}

function mulberry(a) { return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

// ---------------------------------------------------------------- VT exit refinement (model templates vs measured QRS)
function corr(a, b) { const n = Math.min(a.length, b.length); let ma = 0, mb = 0; for (let i = 0; i < n; i++) { ma += a[i]; mb += b[i]; } ma /= n; mb /= n; let sab = 0, saa = 0, sbb = 0; for (let i = 0; i < n; i++) { const x = a[i] - ma, y = b[i] - mb; sab += x * y; saa += x * x; sbb += y * y; } return sab / Math.sqrt(saa * sbb || 1); }
function measuredQRS(lead, ms) { const m = S.meas.med[lead]; if (!m) return null; const fs = S.meas.fs, on = S.meas.on; const n = Math.round(ms * fs / 1000); const o = []; for (let i = 0; i < n; i += 1) o.push(m.sig[on + i] ?? 0); return resampleArr(o, ms); }
function modelQRS(sim, lead, ms) { const L = sim.ecg.leads[lead]; const o = []; for (let i = 0; i < ms; i++) o.push(L[Math.round(sim.vmin) + i] ?? 0); return o; }
function resampleArr(a, n) { const o = []; for (let i = 0; i < n; i++) { const x = i * (a.length - 1) / (n - 1 || 1); const k = Math.floor(x), f = x - k; o.push((a[k] ?? 0) * (1 - f) + (a[k + 1] ?? a[k] ?? 0) * f); } return o; }

async function refineVT(region) {
  const H = S.H, A = H.A;
  const segs = new Set(region.segments);
  let cand = [];
  for (let i = 0; i < H.N; i++) { if (A.typ[i] > 3 || !segs.has(A.seg[i])) continue; if (region.layer === 'endo' ? A.endo[i] : A.trans[i] < 15) cand.push(i); }
  if (!cand.length) for (let i = 0; i < H.N; i++) if (A.typ[i] <= 3 && segs.has(A.seg[i])) cand.push(i);
  // farthest-point sampling
  const pick = [cand[Math.floor(cand.length / 2)]]; const dmin = new Float32Array(cand.length).fill(Infinity);
  while (pick.length < Math.min(28, cand.length)) {
    const p = pick[pick.length - 1]; let bi = 0, bd = -1;
    for (let k = 0; k < cand.length; k++) { const i = cand[k]; const d = (H.pos[3*i]-H.pos[3*p])**2 + (H.pos[3*i+1]-H.pos[3*p+1])**2 + (H.pos[3*i+2]-H.pos[3*p+2])**2; if (d < dmin[k]) dmin[k] = d; if (dmin[k] > bd) { bd = dmin[k]; bi = k; } }
    pick.push(cand[bi]);
  }
  const win = Math.min(160, Math.max(80, (S.meas.qrs || 140)));
  const leads = LEADS.filter(l => S.meas.med[l]);
  const meas = Object.fromEntries(leads.map(l => [l, measuredQRS(l, win)]));
  const res = [];
  for (let k = 0; k < pick.length; k++) {
    const e = toEngine(Object.assign({}, S.scen, { rhythm: 'vt', focus: [pick[k]] }));
    const sim = HE.simulate(H, e);
    let sc = 0; for (const l of leads) sc += corr(modelQRS(sim, l, win), meas[l]);
    res.push({ i: pick[k], score: sc / leads.length });
    setStatus(`Matching VT exit site: model template ${k + 1}/${pick.length} (QRS correlation, cf. Sapp 2017 templates)`);
    if (k % 3 === 2) await new Promise(r => setTimeout(r, 0));
  }
  res.sort((a, b) => b.score - a.score);
  S.vtCands = res.slice(0, 3);
  return res;
}

// ---------------------------------------------------------------- model fit to the measured median beat
// Each candidate model beat is scored by the mean QRS correlation over the 12 leads, with one shared time shift
// (the recorded QRS onset is only an estimate). The fit chooses (1) the activation: myocardial conduction velocity for
// conducted beats, or the exit site for VT, and then (2) the heart's orientation in the chest, which varies by
// about ±30° between people and moves the frontal axis and the precordial transition.
const FIT_LAGS = [-24, -20, -16, -12, -8, -4, 0, 4, 8, 12, 16, 20, 24];
function fitWindow() {
  const m = S.meas, W = Math.round(Math.max(90, Math.min(200, m.qrs || 110))) + 20, out = {};
  for (const l of LEADS) { const md = m.med[l]; if (!md) continue; const s = md.sig, a = new Float64Array(W + 10);
    for (let k = -10; k < W; k++) { const x = m.on + k * m.fs / 1000, i = Math.floor(x), f = x - i; a[k + 10] = (s[i] ?? 0) * (1 - f) + (s[i + 1] ?? s[i] ?? 0) * f; }
    out[l] = a; }
  return out;
}
function fitScore(leads, vmin, M) {
  let best = { s: -9, lag: 0, per: null };
  for (const lag of FIT_LAGS) { let s = 0, n = 0; const per = {};
    for (const l in M) { const a = M[l], L = leads[l], b = new Float64Array(a.length), o = Math.round(vmin) - 10 + lag;
      for (let k = 0; k < a.length; k++) b[k] = L[o + k] ?? 0; const r = corr(a, b); per[l] = r; s += r; n++; }
    if (n && s / n > best.s) best = { s: s / n, lag, per }; }
  return best;
}
const yieldUI = () => new Promise(r => setTimeout(r, 0));
async function fitModel(sc) {
  const H = S.H, M = fitWindow(); if (!Object.keys(M).length) return null;
  HE.setOrientation(H, null);
  const base = Object.assign({}, sc); let best = null, n = 0;
  const tryAct = async (s, extra) => { const sim = HE.simulate(H, toEngine(s)); const f = fitScore(sim.ecg.leads, sim.vmin, M);
    if (!best || f.s > best.s) best = Object.assign({ sc: s, sim }, f, extra || {}); if (++n % 4 === 0) await yieldUI(); return f; };
  let first = null;
  if (sc.rhythm === 'vt') {
    const res = await refineVT(sc.vt);       // exit sites inside the ECG-derived region
    const inReg = res[0];
    // a coarse search over the whole ventricles; it replaces the region's site only when clearly better
    const vent = []; for (let i = 0; i < H.N; i++) if (H.A.typ[i] <= 3 && (H.A.endo[i] || H.A.trans[i] < 15)) vent.push(i);
    const glob = fpsNodes(vent, 36), scored = [];
    for (let k = 0; k < glob.length; k++) { setStatus(`Fitting the model to your ECG: exit site ${k + 1}/${glob.length}`);
      const s = Object.assign({}, sc, { focus: [glob[k]] }), sim = HE.simulate(H, toEngine(s)); scored.push({ i: glob[k], score: fitScore(sim.ecg.leads, sim.vmin, M).s }); if (k % 3 === 2) await yieldUI(); }
    scored.sort((a, b) => b.score - a.score);
    const regS = await tryAct(Object.assign({}, sc, { focus: [inReg.i] }), { site: inReg.i, inRegion: true }); first = regS.s;
    if (scored[0].score > regS.s + 0.05) await tryAct(Object.assign({}, sc, { focus: [scored[0].i] }), { site: scored[0].i, inRegion: false });
  } else {
    if (sc.rhythm === 'atrial') { const fA = await fitAtrialFocus(sc); if (fA) { sc = Object.assign({}, sc, { focus: [fA.i] }); S.atrialFit = fA; } }
    setStatus('Fitting the model to your ECG: conduction velocity…');
    const cvs = [...new Set([sc.myoCV || 0.6, 0.6, 0.5, 0.42].map(v => +v.toFixed(2)))];
    for (const cv of cvs) { const f = await tryAct(Object.assign({}, sc, { myoCV: cv === 0.6 ? undefined : cv })); if (first == null) first = f.s; }
  }
  // orientation: coarse grid then a finer one around the best; angles beyond ±30° are not allowed and every degree
  // costs a little, so a rotation is kept only when it buys a real improvement
  const pen = o => 0.0008 * (Math.abs(o.x) + Math.abs(o.y) + Math.abs(o.z));
  let bo = { x: 0, y: 0, z: 0 }, bs = best.s, bv = best.s, bl = best.lag, k = 0;
  const tryO = async o => { if ([o.x, o.y, o.z].some(v => Math.abs(v) > 30)) return; HE.setOrientation(H, o);
    const e = HE.reforward(H, best.sim, toEngine(best.sc)), f = fitScore(e.leads, best.sim.vmin, M), v = f.s - pen(o);
    if (v > bv) { bv = v; bs = f.s; bo = o; bl = f.lag; } if (++k % 6 === 0) { setStatus(`Fitting the model to your ECG: heart orientation (${k})`); await yieldUI(); } };
  for (const z of [-30, -15, 0, 15, 30]) for (const x of [-30, 0, 30]) for (const y of [-30, 0, 30]) await tryO({ x, y, z });
  const c0 = Object.assign({}, bo);
  for (const dz of [-8, 0, 8]) for (const dx of [-15, 0, 15]) for (const dy of [-15, 0, 15]) await tryO({ x: c0.x + dx, y: c0.y + dy, z: c0.z + dz });
  HE.setOrientation(H, null);
  return { sc: best.sc, site: best.site, inRegion: best.inRegion, orient: bo, lag: bl, s0: first, s1: best.s, s2: bs };
}
// remove the straight line between the window ends (a P wave at a fast rate sits on the slope of the previous T wave)
function detrend(a) { const n = a.length, k = Math.max(1, Math.round(n / 10)); let a0 = 0, a1 = 0; for (let i = 0; i < k; i++) { a0 += a[i]; a1 += a[n - 1 - i]; } a0 /= k; a1 /= k; const o = new Float64Array(n); for (let i = 0; i < n; i++) o[i] = a[i] - (a0 + (a1 - a0) * i / (n - 1)); return o; }
// ectopic atrial focus: the atrial site whose simulated P wave best matches the recorded one (12-lead P correlation)
async function fitAtrialFocus(sc) {
  const m = S.meas, L = m.aw && (m.aw.leads.II || m.aw.main); if (!L) return null;
  const H = S.H, n0 = L.pOn - Math.round(0.01 * m.fs), n1 = L.pOff + Math.round(0.02 * m.fs), W = Math.round((n1 - n0) / m.fs * 1000), M = {};
  for (const l of LEADS) { const md = m.med[l]; if (!md) continue; const a = new Float64Array(W); for (let k = 0; k < W; k++) a[k] = md.sig[Math.round(n0 + k * m.fs / 1000)] ?? 0; M[l] = detrend(a); }
  const atr = []; for (let i = 0; i < H.N; i++) if (H.A.typ[i] === 4 || H.A.typ[i] === 5) atr.push(i);
  // the previous beat's T wave under the P wave is added from the same simulation, one cycle later
  const RR = Math.round(m.rrMed || 800);
  const res = [], done = new Set();
  const evalSite = async (i, k, nT) => {
    if (done.has(i)) return; done.add(i);
    if (k % 4 === 0) { setStatus(`Fitting the model to your ECG: atrial focus ${k + 1}/${nT}`); await yieldUI(); }
    const sim = HE.simulate(H, toEngine(Object.assign({}, sc, { rhythm: 'atrial', focus: [i] })));
    let best = -9; for (const lag of [-20, -12, -6, 0, 6, 12, 20]) { let s2 = 0, n = 0; for (const l in M) { const a = M[l], Lm = sim.ecg.leads[l], b = new Float64Array(a.length); for (let q = 0; q < a.length; q++) { const t = q - 10 + lag; b[q] = (Lm[t] ?? 0) + (Lm[t + RR] ?? 0); } s2 += corr(a, detrend(b)); n++; } best = Math.max(best, s2 / n); }
    res.push({ i, score: best });
  };
  // coarse: sinus node, low right atrium and 30 sites spread over both atria; then 12 sites within 20 mm of the best
  const coarse = [H.A.sa, lowRAFocus()].concat(fpsNodes(atr, 30));
  for (let k = 0; k < coarse.length; k++) await evalSite(coarse[k], k, coarse.length + 12);
  res.sort((a, b) => b.score - a.score);
  const b0 = res[0].i, near = atr.filter(i => Math.hypot(H.pos[3*i] - H.pos[3*b0], H.pos[3*i+1] - H.pos[3*b0+1], H.pos[3*i+2] - H.pos[3*b0+2]) < 20);
  if (near.length > 1) { const loc = fpsNodes(near, 12); for (let k = 0; k < loc.length; k++) await evalSite(loc[k], coarse.length + k, coarse.length + 12); }
  const sa = res.find(r => r.i === H.A.sa); res.sort((a, b) => b.score - a.score);
  return { i: res[0].i, score: res[0].score, saScore: sa.score };
}
function fpsNodes(cand, n) {
  const H = S.H, pick = [cand[Math.floor(cand.length / 2)]], dm = new Float32Array(cand.length).fill(Infinity);
  while (pick.length < Math.min(n, cand.length)) { const p = pick[pick.length - 1]; let bi = 0, bd = -1;
    for (let k = 0; k < cand.length; k++) { const i = cand[k], d = (H.pos[3*i]-H.pos[3*p])**2 + (H.pos[3*i+1]-H.pos[3*p+1])**2 + (H.pos[3*i+2]-H.pos[3*p+2])**2; if (d < dm[k]) dm[k] = d; if (dm[k] > bd) { bd = dm[k]; bi = k; } }
    pick.push(cand[bi]); }
  return pick;
}
function orientText(o) {
  const p = [];
  if (o.z) p.push(`turned ${Math.abs(o.z)}° ${o.z > 0 ? 'counter-clockwise' : 'clockwise'} as seen from the front`);
  if (o.y) p.push(`apex swung ${Math.abs(o.y)}° ${o.y > 0 ? 'backward' : 'forward'} about the vertical axis`);
  if (o.x) p.push(`apex tipped ${Math.abs(o.x)}° ${o.x > 0 ? 'backward' : 'forward'}`);
  return p.length ? p.join('; ') : 'standard orientation kept';
}

// ---------------------------------------------------------------- ECG upload
function consentOK() { try { return localStorage.getItem('conductionsim-consent') === '1'; } catch (e) { return !!S.consent; } }
function askConsent() {
  return new Promise(res => {
    const d = $('#consent'); d.hidden = false; $('#consent-ok').focus();
    const done = ok => { d.hidden = true; if (ok) { S.consent = true; try { localStorage.setItem('conductionsim-consent', '1'); } catch (e) {} } res(ok); };
    $('#consent-ok').onclick = () => done(true); $('#consent-no').onclick = () => done(false);
  });
}
async function loadSample(name, label) {
  setStatus('Loading sample: ' + label + ' …');
  const r = await fetch('samples/' + name + '.png'); const blob = await r.blob();
  const bmp = await createImageBitmap(blob);
  const c = document.createElement('canvas'); c.width = bmp.width; c.height = bmp.height; c.getContext('2d').drawImage(bmp, 0, 0);
  S.rowOverride = null; S.img = c; S.sampleName = label;
  if (window.EKGShare && !S.restoring) S.srcT = EKGShare.save({ kind: 'sample', name, label });
  analyseImage();
}
async function handleFile(file) {
  if (!consentOK() && !(await askConsent())) { setStatus('Upload cancelled.'); return; }
  S.sampleName = null; traceNetReady();
  setStatus('Reading ' + file.name + ' …');
  let canvas;
  try {
    if (/pdf$/i.test(file.type) || /\.pdf$/i.test(file.name)) canvas = await renderPdf(file);
    else canvas = await renderImage(file);
  } catch (err) { setStatus('Could not open the file: ' + err.message, true); return; }
  S.img = canvas;
  if (window.EKGShare) S.srcT = EKGShare.save({ kind: 'upload', name: file.name, img: EKGShare.toJPEG(canvas) });
  analyseImage();
}
async function renderImage(file) {
  const url = URL.createObjectURL(file); const img = new Image(); img.src = url; await img.decode();
  const sc = Math.min(1, 2400 / img.naturalWidth); const c = document.createElement('canvas'); c.width = Math.round(img.naturalWidth * sc); c.height = Math.round(img.naturalHeight * sc);
  const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height); x.drawImage(img, 0, 0, c.width, c.height); URL.revokeObjectURL(url); return c;
}
let pdfjs = null;
async function renderPdf(file) {
  const base = new URL('vendor/pdfjs/', document.baseURI).href;
  if (!pdfjs) { pdfjs = await import(base + 'pdf.min.js'); pdfjs.GlobalWorkerOptions.workerSrc = base + 'pdf.worker.min.js'; }
  const doc = await pdfjs.getDocument({ data: new Uint8Array(await file.arrayBuffer()), isEvalSupported: false, standardFontDataUrl: base + 'standard_fonts/', wasmUrl: base + 'wasm/' }).promise;
  const page = await doc.getPage(1);
  const v0 = page.getViewport({ scale: 1 }); const scale = Math.min(4, 2200 / Math.max(v0.width, v0.height) * (v0.width > v0.height ? 1 : 1.0));
  const vp = page.getViewport({ scale });
  const c = document.createElement('canvas'); c.width = Math.round(vp.width); c.height = Math.round(vp.height);
  const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height);
  await page.render({ canvasContext: x, viewport: vp }).promise;
  // landscape ECG printed on a portrait page: rotate so that time runs left->right
  if (c.height > c.width * 1.15) { const r = document.createElement('canvas'); r.width = c.height; r.height = c.width; const rx = r.getContext('2d'); rx.translate(r.width, 0); rx.rotate(Math.PI / 2); rx.drawImage(c, 0, 0); return r; }
  return c;
}

// ---- learned trace finder: loaded on first use; masks cached per prepared image and scale
let tnPromise = null;
function traceNetReady() {
  if (typeof TraceNet === 'undefined') return Promise.resolve(false);
  if (!tnPromise) tnPromise = TraceNet.load(new URL('model/', document.baseURI).href).then(() => true).catch(e => { console.warn('TraceNet unavailable', e); return false; });
  return tnPromise;
}
const tnCache = new Map();
function netMaskCached(img, pxPerMm) {
  const d = img.data, n = d.length; let h = 0; for (let i = 0; i < n; i += 4093) h = (h * 31 + d[i]) | 0;
  const key = img.width + 'x' + img.height + '@' + pxPerMm.toFixed(2) + '#' + h;
  if (!tnCache.has(key)) { if (tnCache.size > 4) tnCache.clear(); tnCache.set(key, TraceNet.maskFor(img, pxPerMm)); }
  return tnCache.get(key);
}

async function analyseImage(opts) {
  const c = S.img; if (!c) return;
  const ctx = c.getContext('2d'); const im = ctx.getImageData(0, 0, c.width, c.height);
  const o = Object.assign({}, opts || {});
  const lay = $('#sel-layout').value; if (lay !== 'auto') o.layout = lay;
  o.speed = parseFloat($('#sel-speed').value) || 25; 
  if (S.rowOverride) o.rows = S.rowOverride;
  let D, m;
  try { D = DG.digitize(im, o); } catch (err) { setStatus('Digitisation failed: ' + err.message, true); return; }
  m = DG.measure(D);
  // second reading with the learned trace finder (TraceNet); it wins when the two readings disagree on the beat count
  const net = S.sampleName ? false : await traceNetReady();   // bundled samples are clean; uploads get the second look
  if (net) {
    setStatus('Checking the trace with the neural trace finder…'); await new Promise(r => setTimeout(r, 30));
    try {
      const D2 = DG.digitize(im, Object.assign({}, o, { traceMask: netMaskCached }));
      if (D2.traceSource === 'net') { const m2 = DG.measure(D2);
        if (m2.ok && (!m.ok || Math.abs(m2.nBeats - m.nBeats) > 1)) { D = D2; m = m2; } }
    } catch (e) { console.warn('TraceNet reading failed', e); }
  }
  S.dig = D; S.pList = null;
  $('#sel-layout').dataset.auto = D.layout;
  if (!m.ok) { setStatus('Could not find usable lead traces — adjust layout / rows (drag the blue row lines) and re-analyse.', true); drawOverlay(); return; }
  S.meas = m;
  // recording duration from the widest row
  const rowsSec = (D.debug.totalSec || 10);
  S.rec = { duration: Math.max(2.5, Math.min(30, rowsSec)), D };
  const out = IP.interpret(m);
  S.interp = out;
  const sc = out.scenario;
  S.vtCands = [];
  buildTimeline.call(null);
  S.orient = null; S.fitLag = 0; S.fitCV = undefined; S.atrialFit = null;
  if (sc.rhythm === 'vt') runScenario(Object.assign({}, sc, { rhythm: 'vt', focus: [firstInSegments(sc.vt.segments)] }), { keepTimeline: true });
  const fit = await fitModel(sc);
  if (fit) {
    const A = S.H.A;
    S.orient = fit.orient; S.fitLag = fit.lag; S.fitCV = fit.sc.myoCV;
    if (sc.rhythm === 'vt') {
      out.findings.push({ k: 'Model exit-site match', v: `${IP.SEGNAME[A.seg[fit.site]]}${fit.inRegion ? '' : ' (outside the ECG-derived region)'}`, d: fit.inRegion ? 'best of the candidate exit sites inside the ECG-derived region; runners-up: ' + S.vtCands.slice(1).map(c => IP.SEGNAME[A.seg[c.i]]).join(', ') : 'a whole-heart search matched the QRS clearly better than any site inside the ECG-derived region', ref: 'template matching of QRS morphology, after Sapp et al. 2017' });
      setMarkers(fit.inRegion ? S.vtCands.map(c => c.i) : [fit.site], [[0.2, 1, 0.9], [0.9, 0.9, 0.9], [0.6, 0.6, 0.6]]);
    } else setMarkers([]);
    if (S.atrialFit && fit.sc.rhythm === 'atrial') { const A2 = S.H.A, fa = S.atrialFit, ra = A2.typ[fa.i] === 4 ? 'right' : 'left', y = S.H.pos[3 * fa.i + 1], ys = S.H.pos[3 * A2.sa + 1];
      out.findings.push({ k: 'Model atrial focus', v: `${ra} atrium, ${y < ys - 25 ? 'low' : y < ys - 10 ? 'mid' : 'high'}`, d: `atrial site whose simulated P wave best matches yours (P correlation ${fa.score.toFixed(2)}; sinus node ${fa.saScore.toFixed(2)})` }); }
    out.findings.push({ k: 'Model fit to your ECG', v: `QRS correlation ${fit.s0.toFixed(2)} → ${fit.s2.toFixed(2)}`, d: `mean over the leads, after fitting ${sc.rhythm === 'vt' ? 'the exit site' : 'ventricular conduction velocity' + (fit.sc.myoCV ? ` (${fit.sc.myoCV} m/s)` : '')} and the heart's orientation in the chest (${orientText(fit.orient)}; the 3D view keeps the standard orientation); recorded beat shifted ${fit.lag} ms against the model` });
    runScenario(fit.sc, { keepTimeline: true });
  } else { setMarkers([]); runScenario(sc, { keepTimeline: true }); }
  buildTimeline(); S.t = S.timeline.onsets[0] ? Math.max(0, S.timeline.onsets[0] - 0.25) : 0;
  if (!S.sampleName) $('#sel-demo').value = '';
  setStatus((S.sampleName ? 'Sample ECG (' + S.sampleName + '): ' : '') + (sc.lowQuality ? 'Low tracing quality — check the overlay. ' : '') + `Analysed ${D.layout} layout · ${D.pxPerMm.toFixed(2)} px/mm (${D.calNote}) · ${m.nBeats} beats. Check the overlay; drag blue row lines if a lead is mis-traced.`);
  drawOverlay(); showTab('ecg'); updatePSum();
}
// low right atrium near the coronary sinus ostium: the lowest right-atrial node 12-30 mm from the AV node
function lowRAFocus() {
  if (S.lowRA != null) return S.lowRA; const H = S.H, A = H.A, av = A.marks.avn.map(v => v * HE.K); let lo = A.sa, by = Infinity;
  for (let i = 0; i < H.N; i++) if (A.typ[i] === 4) { const d = Math.hypot(H.pos[3*i] - av[0], H.pos[3*i+1] - av[1], H.pos[3*i+2] - av[2]); if (d > 12 && d < 30 && H.pos[3*i+1] < by) { by = H.pos[3*i+1]; lo = i; } }
  return (S.lowRA = lo);
}
// label positions for the atrial pathways: the middle node of each kind's chain, and the oval fossa centre
function atrialPathLabels(A, H) {
  const by = {}; for (let k = 0; k < A.fast.length; k += 3) (by[A.fast[k + 2]] = by[A.fast[k + 2]] || []).push(A.fast[k + 1]);
  const at = (kind, f) => { const l = by[kind]; if (!l) return null; const n = l[Math.floor(l.length * (f || 0.5))]; return [H.pos[3*n], H.pos[3*n+1], H.pos[3*n+2]]; };
  const out = [['Bachmann\u2019s bundle', at(1, 0.3)], ['Terminal crest', at(2, 0.55)], ['Precaval band', at(3)], ['Fast pathway', at(5, 0.6)], ['Slow pathway', at(4, 0.5)], ['Posterior interatrial route', at(6)]];
  if (A.fossa) out.push(['Oval fossa', A.fossa.c.map(v => v * HE.K)]);
  return out.filter(x => x[1]);
}
function firstInSegments(segs) { const A = S.H.A; for (let i = 0; i < S.H.N; i++) if (A.typ[i] <= 3 && A.endo[i] && segs.includes(A.seg[i])) return i; return 0; }

// ---------------------------------------------------------------- ECG overlay with cursor
function drawOverlay() {
  const cnv = $('#ecg-img'); const c = S.img; const wrap = $('#ecg-wrap');
  if (!c) { wrap.classList.add('empty'); return; }
  wrap.classList.remove('empty');
  const W = wrap.clientWidth || 400; const sc = W / c.width; cnv.width = Math.round(W * 2); cnv.height = Math.round(c.height * sc * 2); cnv.style.height = (c.height * sc) + 'px';
  const x = cnv.getContext('2d'); x.setTransform(2 * sc, 0, 0, 2 * sc, 0, 0); x.drawImage(c, 0, 0);
  const D = S.dig; if (!D) return;
  const lw = 1 / sc;
  if ($('#chk-trace').checked) {
    const cols = ['#e3342f', '#9b51e0', '#f2994a', '#2d9cdb', '#27ae60', '#eb5757'];
    for (const t of D.debug.traces) { x.strokeStyle = cols[t.r % cols.length]; x.globalAlpha = 0.75; x.lineWidth = 1.4 * lw; x.beginPath(); t.y.forEach((y, i) => i ? x.lineTo(t.x0 + i, y) : x.moveTo(t.x0, y)); x.stroke(); }
    x.globalAlpha = 1;
    x.font = `${12 * lw}px system-ui`; x.fillStyle = '#0a7d3b';
    for (const col of D.debug.cols) { x.strokeStyle = 'rgba(10,125,59,.5)'; x.lineWidth = lw; x.strokeRect(col[0], col[2], col[1] - col[0], col[3] - col[2]); x.fillText(col[4].replace('*', ' (rhythm)'), col[0] + 3 * lw, col[2] + 13 * lw); }
  }
  // P-wave markers on the rhythm strip(s) and lead II window
  if (S.meas && S.meas.pBeats) {
    S.pMarks = [];
    for (const col of D.debug.cols) {
      if (!(col[4].endsWith('*') || col[4] === 'II')) continue;
      const pps = col[7] || D.pxPerMm * D.speed, yb = D.rows[col[6]] - 7.5 * D.pxPerMm;
      for (const p of S.meas.pBeats) { const xx = col[5] + p.t * pps; if (xx < col[0] || xx > col[1]) continue;
        const r = 6 * lw; x.beginPath(); x.moveTo(xx - r, yb - r * 1.4); x.lineTo(xx + r, yb - r * 1.4); x.lineTo(xx, yb); x.closePath();
        x.fillStyle = p.user ? '#ffffff' : '#322f2b'; x.strokeStyle = p.user ? '#322f2b' : '#ffffff'; x.lineWidth = 1.5 * lw; x.fill(); x.stroke();
        S.pMarks.push({ t: p.t, x: xx, y: yb }); }
    }
  }
  x.strokeStyle = 'rgba(40,110,255,.85)'; x.lineWidth = 1.5 * lw; x.setLineDash([6 * lw, 4 * lw]);
  for (const y of D.rows) { x.beginPath(); x.moveTo(0, y); x.lineTo(c.width, y); x.stroke(); }
  x.setLineDash([]);
  // cursor
  const t = S.t; const pxs = D.pxPerMm * D.speed;
  x.strokeStyle = '#565149'; x.lineWidth = 2.2 * lw; x.fillStyle = 'rgba(86,81,73,.14)';
  for (const col of D.debug.cols) {
    const xa = col[5]; const xc = xa + t * (col[7] || pxs);
    if (xc >= col[0] && xc <= col[1]) { x.fillRect(xc - 6 * lw, col[2], 12 * lw, col[3] - col[2]); x.beginPath(); x.moveTo(xc, col[2]); x.lineTo(xc, col[3]); x.stroke(); }
  }
  S.ovScale = sc;
}
// P-wave editing: tap a marker to remove it, tap the tracing to add a P wave at that time
function editP(px, py) {
  const D = S.dig, tolX = 11 / S.ovScale, tolY = 16 / S.ovScale; // css px around the marker
  let list = (S.pList || S.meas.pBeats.map(p => p.t)).slice();
  const hit = (S.pMarks || []).filter(m => Math.abs(m.x - px) < tolX && py > m.y - 2 * tolY && py < m.y + 0.5 * tolY).sort((a, b) => Math.abs(a.x - px) - Math.abs(b.x - px))[0];
  if (hit) list = list.filter(t => Math.abs(t - hit.t) > 0.004);
  else {
    const col = D.debug.cols.find(c => px >= c[0] && px <= c[1] && py >= c[2] && py <= c[3]); if (!col) return;
    const t = (px - col[5]) / (col[7] || D.pxPerMm * D.speed); if (list.some(q => Math.abs(q - t) < 0.08)) return; list.push(t);
  }
  S.pList = list.sort((a, b) => a - b); remeasure();
}
function remeasure() {
  const D = S.dig; if (!D) return;
  const m = DG.measure(D, S.pList ? { pOverride: S.pList } : {}); if (!m.ok) return;
  S.meas = m; const out = IP.interpret(m); S.interp = out; const sc = out.scenario;
  if (sc.rhythm !== 'vt' && S.fitCV) sc.myoCV = S.fitCV;
  if (sc.rhythm === 'atrial' && S.atrialFit) sc.focus = [S.atrialFit.i];
  if (sc.rhythm === 'vt') runScenario(Object.assign({}, sc, { focus: [firstInSegments(sc.vt.segments)] }), { keepTimeline: true });
  else { setMarkers([]); runScenario(sc, { keepTimeline: true }); }
  buildTimeline(); drawStrip(); drawOverlay(); renderFindings(); updatePSum();
  const rf = out.findings.find(f => f.k === 'Rhythm'); setStatus((S.pList ? 'P waves edited — ' : '') + (rf ? rf.v : ''));
}
function updatePSum() {
  const m = S.meas; $('#btn-pedit').disabled = !(S.dig && m && m.ok);
  $('#btn-pauto').hidden = !S.pList; $('#p-sum').textContent = m && m.ok && m.pBeats ? `${m.pBeats.length} P wave${m.pBeats.length === 1 ? '' : 's'}${S.pList ? ' (edited)' : ''}` : '';
}
function overlayRowDrag() {
  const cnv = $('#ecg-img'); let drag = -1;
  const toImg = e => { const r = cnv.getBoundingClientRect(); return [(e.clientX - r.left) / S.ovScale, (e.clientY - r.top) / S.ovScale]; };
  cnv.addEventListener('pointerdown', e => {
    if (!S.dig) return; const [px, py] = toImg(e); const rows = S.dig.rows;
    if (S.pEdit && S.meas && S.meas.ok) { editP(px, py); return; }
    let bi = -1, bd = 12 / S.ovScale; rows.forEach((y, i) => { if (Math.abs(y - py) < bd) { bd = Math.abs(y - py); bi = i; } });
    if (bi >= 0) { drag = bi; S.rowOverride = rows.slice(); cnv.setPointerCapture(e.pointerId); }
    else { // click on a trace: seek to that time
      const D = S.dig; const col = D.debug.cols.find(c => px >= c[0] && px <= c[1] && py >= c[2] && py <= c[3]);
      if (col) { S.t = Math.max(0, (px - col[5]) / (col[7] || D.pxPerMm * D.speed)); S.playing = false; syncPlay(); }
    }
  });
  cnv.addEventListener('pointermove', e => { if (drag < 0) return; const [, py] = toImg(e); S.rowOverride[drag] = py; S.dig.rows[drag] = py; drawOverlay(); });
  cnv.addEventListener('pointerup', () => { if (drag >= 0) { drag = -1; analyseImage(); } });
}

// ---------------------------------------------------------------- strip & comparison plots
function drawStrip() {
  const cnv = $('#strip'); const W = cnv.clientWidth, H = cnv.clientHeight; const dpr = Math.min(2, devicePixelRatio || 1);
  cnv.width = W * dpr; cnv.height = H * dpr; const x = cnv.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0);
  x.clearRect(0, 0, W, H);
  const TL = S.timeline; if (!TL || !S.sim) return;
  const dur = TL.dur, L = S.sim.ecg.leads.II, vmin = S.sim.vmin;
  // build model lead II over the recording timeline
  // model lead II along the recording timeline, using the same beat mapping as the 3D animation
  const n = Math.round(dur * 250), y = new Float32Array(n);
  const split = TL.aOnsets || TL.flutter || S.scen.rhythm === 'af'; const cut = Math.round(vmin - 12);
  for (let i = 0, k = -1; i < n; i++) {
    const t = i / 250;
    while (k + 1 < TL.onsets.length && TL.onsets[k + 1] - vmin / 1000 <= t) k++;
    if (k < 0) continue;
    const tau = Math.round((t - TL.onsets[k]) * 1000 + vmin);
    if (tau >= (split ? cut : 0) && tau < L.length) y[i] = L[tau];
  }
  if (TL.aOnsets) { // P waves at each atrial activation (from a conducted beat's atrial part)
    const LP = (S.simP || S.sim).ecg.leads.II, pEnd = Math.round((S.simP || S.sim).vmin - 12);
    for (const a of TL.aOnsets) { const i0 = Math.round(a * 250); for (let k = 0; k * 4 < pEnd; k++) { const i = i0 + k; if (i >= 0 && i < n) y[i] += LP[k * 4] || 0; } }
  } else if (TL.flutter) { // negative sawtooth flutter waves in II
    const cl = TL.flutter.cl; for (let i = 0; i < n; i++) { const ph = ((i * 4) % cl) / cl; y[i] += ph < 0.75 ? 0.08 - 0.28 * ph / 0.75 : -0.2 + 0.28 * (ph - 0.75) / 0.25; }
  } else if (S.scen.rhythm === 'af') { for (let i = 0; i < n; i++) y[i] += 0.035 * Math.sin(i * 0.19) * Math.sin(i * 0.071 + 1) + 0.02 * Math.sin(i * 0.31); }
  S.stripY = y;
  // measured rhythm strip if present
  let meas = null; if (S.rec && S.dig && S.dig.segs.rhythm && S.dig.segs.rhythm.length) { const r = S.dig.segs.rhythm.find(s => s.name === 'II') || S.dig.segs.rhythm[0]; meas = r; }
  x.strokeStyle = 'rgba(255,255,232,.06)'; for (let s = 0; s < dur; s += 0.2) { const px = s / dur * W; x.beginPath(); x.moveTo(px, 0); x.lineTo(px, H); x.stroke(); }
  const mid = H * 0.55, sc = H * 0.28;
  if (meas) { x.strokeStyle = 'rgba(170,176,165,.55)'; x.lineWidth = 1; x.beginPath(); for (let i = 0; i < meas.sig.length; i += 2) { const px = (meas.t0 + i / meas.fs) / dur * W, py = mid - meas.sig[i] * sc; i ? x.lineTo(px, py) : x.moveTo(px, py); } x.stroke(); }
  x.strokeStyle = '#ddd78d'; x.lineWidth = 1.4; x.beginPath(); for (let i = 0; i < n; i++) { const px = i / n * W, py = mid - y[i] * sc; i ? x.lineTo(px, py) : x.moveTo(px, py); } x.stroke();
  x.fillStyle = '#a9a08f'; x.font = '11px system-ui'; x.fillText(meas ? 'II  recorded (grey) · model (green)' : 'II  model', 6, 12);
}
function drawCompare() {
  const cnv = $('#cmp'); const W = cnv.clientWidth, Hh = cnv.clientHeight; const dpr = Math.min(2, devicePixelRatio || 1);
  cnv.width = W * dpr; cnv.height = Hh * dpr; const x = cnv.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0);
  x.clearRect(0, 0, W, Hh);
  if (!S.sim) return;
  const cols = 4, rows = 3, cw = W / cols, ch = Hh / rows;
  const order = [['I', 'aVR', 'V1', 'V4'], ['II', 'aVL', 'V2', 'V5'], ['III', 'aVF', 'V3', 'V6']];
  const sim = S.sim, t0 = sim.vmin - 260, t1 = sim.vmin + 520, span = t1 - t0;
  const m = S.meas && S.meas.ok ? S.meas : null;
  // amplitude fit of model to measured (single gain)
  let g = 1;
  if (m) { let num = 0, den = 0; for (const l of LEADS) { const md = m.med[l]; if (!md) continue; for (let k = 0; k < 140; k += 2) { const a = sim.ecg.leads[l][Math.round(sim.vmin) + k + (S.fitLag || 0)] || 0, b = md.sig[m.on + Math.round(k * m.fs / 1000)] || 0; num += a * b; den += a * a; } } if (den) g = Math.max(0.2, Math.min(5, Math.abs(num / den))); }
  S.cmpGain = g;
  let mx = 0.6; for (const l of LEADS) { const L = sim.ecg.leads[l]; for (let b = Math.max(0, t0); b < Math.min(L.length, t1); b += 3) mx = Math.max(mx, Math.abs(L[b] * g)); if (m && m.med[l]) for (const v of m.med[l].sig) mx = Math.max(mx, Math.abs(v)); }
  const ys = ch * 0.42 / mx;
  for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
    const l = order[r][c]; const ox = c * cw, oy = r * ch + ch / 2;
    x.strokeStyle = 'rgba(255,255,232,.07)'; x.strokeRect(ox + 0.5, r * ch + 0.5, cw - 1, ch - 1);
    x.fillStyle = '#a9a08f'; x.font = '11px system-ui'; x.fillText(l, ox + 5, r * ch + 13);
    if (m && m.med[l]) { const md = m.med[l].sig; x.strokeStyle = 'rgba(200,196,180,.65)'; x.lineWidth = 1.2; x.beginPath(); let first = true; for (let i = 0; i < md.length; i++) { const tt = (i - m.on) / m.fs * 1000 + sim.vmin + (S.fitLag || 0); if (tt < t0 || tt > t1) continue; const px = ox + (tt - t0) / span * cw, py = oy - md[i] * ys; first ? x.moveTo(px, py) : x.lineTo(px, py); first = false; } x.stroke(); }
    const L = sim.ecg.leads[l]; x.strokeStyle = '#46423b'; x.lineWidth = 1.3; x.beginPath(); for (let b = Math.max(0, t0); b < Math.min(L.length, t1); b += 2) { const px = ox + (b - t0) / span * cw, py = oy - L[b] * g * ys; b === Math.max(0, t0) ? x.moveTo(px, py) : x.lineTo(px, py); } x.stroke();
  }
  S.cmpGeom = { t0, span, cw, ch, cols, rows, ys, g, order };
  S.ph = null; // geometry changed: restart the phosphor trail
}
function drawCursors() {
  // rhythm-strip cursor line
  const c1 = $('#strip-cur'); const TL = S.timeline; if (!TL) return;
  { const W = c1.clientWidth, H = c1.clientHeight; if (c1.width !== W || c1.height !== H) { c1.width = W; c1.height = H; }
    const x = c1.getContext('2d'); x.clearRect(0, 0, W, H); x.strokeStyle = '#eadcc6'; x.lineWidth = 1.5;
    const px = S.t / TL.dur * W; x.beginPath(); x.moveTo(px, 0); x.lineTo(px, H); x.stroke(); }
  drawPhosphor();
}
// median-beat panel: a phosphor dot rides each model trace and leaves a slowly fading trail (CRT style)
function drawPhosphor() {
  const cnv = $('#cmp-cur'), G2 = S.cmpGeom; if (!cnv || !G2 || !S.sim) return;
  const dpr = Math.min(2, window.devicePixelRatio || 1), W = cnv.clientWidth, H = cnv.clientHeight;
  const PW = Math.round(W * dpr), PH = Math.round(H * dpr);
  if (cnv.width !== PW || cnv.height !== PH) { cnv.width = PW; cnv.height = PH; S.ph = null; }
  if (!S.phC || S.phC.width !== PW || S.phC.height !== PH) { S.phC = document.createElement('canvas'); S.phC.width = PW; S.phC.height = PH; S.ph = null; }
  const tr = S.phC.getContext('2d'); tr.setTransform(dpr, 0, 0, dpr, 0, 0);
  const now = performance.now(), dt = S.phT ? Math.min(0.25, (now - S.phT) / 1000) : 0; S.phT = now;
  if (!S.ph) { tr.setTransform(1, 0, 0, 1, 0, 0); tr.clearRect(0, 0, PW, PH); tr.setTransform(dpr, 0, 0, dpr, 0, 0); }
  // the trail fades exponentially (time constant ~0.8 s of wall-clock time)
  tr.globalCompositeOperation = 'destination-out'; tr.fillStyle = `rgba(0,0,0,${1 - Math.exp(-dt / 0.8)})`; tr.fillRect(0, 0, W, H);
  tr.globalCompositeOperation = 'source-over';
  const tv = S.tv, inWin = isFinite(tv) && tv >= G2.t0 && tv <= G2.t0 + G2.span;
  let pts = null;
  if (inWin) {
    pts = [];
    for (let r = 0; r < G2.rows; r++) for (let c = 0; c < G2.cols; c++) {
      const L = S.sim.ecg.leads[G2.order[r][c]]; const v = L ? (L[Math.round(tv)] || 0) : 0;
      pts.push([c * G2.cw + (tv - G2.t0) / G2.span * G2.cw, r * G2.ch + G2.ch / 2 - v * G2.g * G2.ys]);
    }
    const prev = S.ph;
    if (prev && tv > prev.tv && tv - prev.tv < 60) {
      tr.lineCap = 'round'; tr.lineJoin = 'round';
      tr.strokeStyle = 'rgba(221,215,141,0.35)'; tr.lineWidth = 6; tr.beginPath(); pts.forEach((p, k) => { tr.moveTo(prev.pts[k][0], prev.pts[k][1]); tr.lineTo(p[0], p[1]); }); tr.stroke();
      tr.strokeStyle = 'rgba(236,232,190,0.95)'; tr.lineWidth = 2; tr.beginPath(); pts.forEach((p, k) => { tr.moveTo(prev.pts[k][0], prev.pts[k][1]); tr.lineTo(p[0], p[1]); }); tr.stroke();
    }
    S.ph = { tv, pts };
  } else S.ph = null;
  // compose: trail, then the bright beam spot on top
  const x = cnv.getContext('2d'); x.setTransform(1, 0, 0, 1, 0, 0); x.clearRect(0, 0, PW, PH); x.drawImage(S.phC, 0, 0);
  if (pts) {
    x.setTransform(dpr, 0, 0, dpr, 0, 0);
    for (const [px, py] of pts) {
      if (!isFinite(px) || !isFinite(py)) continue;
      const gr = x.createRadialGradient(px, py, 0, px, py, 7);
      gr.addColorStop(0, 'rgba(248,246,230,1)'); gr.addColorStop(0.25, 'rgba(228,224,170,0.9)'); gr.addColorStop(0.6, 'rgba(221,215,141,0.35)'); gr.addColorStop(1, 'rgba(221,215,141,0)');
      x.fillStyle = gr; x.beginPath(); x.arc(px, py, 7, 0, Math.PI * 2); x.fill();
    }
  }
}
function renderBeatTicks() {
  const box = $('#ticks'); box.innerHTML = ''; const TL = S.timeline; if (!TL) return;
  for (const o of TL.onsets) { const d = document.createElement('i'); d.style.left = (o / TL.dur * 100) + '%'; box.appendChild(d); }
  $('#seek').max = TL.dur;
}

// ---------------------------------------------------------------- panels
function renderFindings() {
  const box = $('#findings'); if (!box) return; const F = (S.interp && S.rec) ? S.interp.findings : demoFindings();
  box.innerHTML = F.map(f => `<div class="f"><div class="fk">${esc(f.k)}</div><div class="fv">${esc(f.v)}</div>${f.d ? `<div class="fd">${esc(f.d)}</div>` : ''}${f.ref ? `<div class="fr">${esc(f.ref)}</div>` : ''}</div>`).join('');
  const sim = S.sim; if (!sim) return;
  const A = S.H.A; let firstSeg = null, lastSeg = null, fi = Infinity, la = -Infinity;
  for (let i = 0; i < S.H.N; i++) if (A.typ[i] <= 3 && isFinite(sim.at[i])) { if (sim.at[i] < fi) { fi = sim.at[i]; firstSeg = A.seg[i]; } if (sim.at[i] > la) { la = sim.at[i]; lastSeg = A.seg[i]; } }
  $('#model-sum').innerHTML = `<b>Model activation</b>: ventricles ${Math.round(sim.vmax - sim.vmin)} ms total (first: ${esc(IP.SEGNAME[firstSeg] || '')}; last: ${esc(IP.SEGNAME[lastSeg] || '')})` + (sim.amin != null ? ` · atria ${Math.round(sim.amax - sim.amin)} ms` : '') + (S.scen.rhythm !== 'vt' && S.scen.rhythm !== 'focal' ? ` · AV-nodal delay ${Math.round(sim.avnDelay)} ms` : '') + ` · solved in ${Math.round(S.simMs || 0)} ms`;
}
function demoFindings() { const d = DEMOS[$('#sel-demo').value]; return d ? [{ k: 'Demonstration', v: d.label, d: d.note }] : [{ k: 'Manual scenario', v: 'Parameters set in the Model tab', d: 'Upload a 12-lead ECG (PDF/JPEG/PNG) to derive the scenario automatically.' }]; }
function esc(s) { return String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c])); }
function setStatus(t, err) { const s = $('#status'); s.textContent = t; s.classList.toggle('err', !!err); }
function showTab(n) { document.querySelectorAll('.tab').forEach(b => b.classList.toggle('on', b.dataset.t === n)); document.querySelectorAll('.pane').forEach(p => p.classList.toggle('on', p.id === 'pane-' + n)); if (n === 'ecg') { drawOverlay(); } drawCompare(); }

function refreshModelPanel() {
  const sc = S.scen;
  $('#m-hr').value = Math.round(sc.hr || 70);
  $('#m-pr').value = Math.round(sc.pr || 160);
}
function scenarioFromPanel() {
  const sc = Object.assign({}, S.scen);
  const clampIn = (id, lo, hi, d) => { let v = Math.round(+$(id).value); if (!isFinite(v) || !v) v = d; v = Math.max(lo, Math.min(hi, v)); $(id).value = v; return v; };
  sc.hr = clampIn('#m-hr', 30, 250, 70); sc.pr = clampIn('#m-pr', 80, 500, 160); sc.blocks = Object.assign({}, S.scen.blocks || {});
  return sc;
}

const DEMOS = {
  normal: { label: 'Normal sinus rhythm', sc: { rhythm: 'sinus', hr: 68, pr: 160 }, note: 'SA node → atria (Bachmann’s bundle) → AV node delay → His → bundle branches → Purkinje. Earliest LV activation mid-septum, latest posterobasal LV (Durrer; Kloosterman 2025).' },
  avb1: { label: 'First-degree AV block', sc: { rhythm: 'sinus', hr: 64, pr: 280 }, note: 'Prolonged AV-nodal delay (PR 280 ms); ventricular sequence unchanged.' },
  lbbb: { label: 'Left bundle branch block', sc: { rhythm: 'sinus', hr: 70, pr: 170, blocks: { LBB: 1 } }, note: 'LV activated across the septum from the right; posterolateral wall last (Ponnusamy et al.).' },
  rbbb: { label: 'Right bundle branch block', sc: { rhythm: 'sinus', hr: 70, pr: 160, blocks: { RBB: 1 } }, note: 'RV free wall activated late through septal myocardium.' },
  lafb: { label: 'Left anterior fascicular block', sc: { rhythm: 'sinus', hr: 70, pr: 160, blocks: { LAF: 1 } }, note: 'Anterosuperior LV activated via the posterior fascicle.' },
  af: { label: 'Atrial fibrillation', sc: { rhythm: 'af', hr: 95, pr: 160 }, note: 'Rapid firing from the pulmonary-vein sleeves (mostly the left superior PV) breaks up into fibrillatory conduction across remodelled atria; irregular conduction through the AV node.' },
  afl: { label: 'Atrial flutter, 2:1 conduction', sc: { rhythm: 'afl', hr: 136, pr: 160, flutterCL: 220, ratio: 2 }, note: 'Counter-clockwise macro-reentry around the tricuspid annulus (cycle 220 ms, ~270/min); every second flutter wave conducts.' },
  eat: { label: 'Atrial tachycardia, low right atrial focus', sc: { rhythm: 'atrial', hr: 140, pr: 130, atrialFocus: 'lowRA' }, note: 'An ectopic focus low in the right atrium, near the coronary sinus ostium, activates the atria from below: P waves are inverted in II, III and aVF (superior P axis). Each P wave is followed by its atrial repolarization (Ta) wave of opposite sign, which at this rate reaches into the PR and ST segments (Bhardwaj et al. 2026).' },
  er: { label: 'Early repolarization (inferolateral J waves)', sc: { rhythm: 'sinus', hr: 54, pr: 160, er: { region: 'inferolateral', notch: 0.1, apdShort: 40 } }, note: 'Phase-1 notch (Ito) in patches of inferior and lateral LV epicardium gives J waves in II, aVF, I, aVL and V5–V6; the same patches lose their action-potential dome and repolarize ~40 ms early, leaving steep repolarization gradients at their borders. Activation is unchanged (Zhang et al., JACC EP 2017).' },
  aflv: { label: 'Atrial flutter, variable conduction', sc: { rhythm: 'afl', hr: 85, pr: 160, flutterCL: 200, ratios: [[2, 30], [3, 18], [4, 26], [5, 8], [6, 8], [7, 4], [8, 6]] }, note: 'The same tricuspid-annulus circuit at 300/min (cycle 200 ms); the AV node conducts anywhere from every 2nd to every 8th flutter wave, so the ventricular rhythm is irregular while the flutter waves march through unchanged.' },
  wenck: { label: 'Second-degree AV block, Mobitz I (Wenckebach)', sc: { rhythm: 'wenck', hr: 60, atrialRate: 80, pr: 180 }, note: 'AV-nodal conduction slows beat by beat (PR 180 → 290 → 340 ms) until one P wave is blocked (4:3).' },
  mobitz2: { label: 'Second-degree AV block, Mobitz II', sc: { rhythm: 'mobitz2', hr: 53, atrialRate: 80, pr: 170 }, note: 'Constant PR; every third P wave fails to conduct (infranodal block, 3:2).' },
  avb2: { label: 'Second-degree AV block, 2:1', sc: { rhythm: 'avb2', hr: 40, atrialRate: 80, pr: 170 }, note: 'Every other P wave is blocked; Mobitz type cannot be told from 2:1 conduction alone.' },
  avnrt: { label: 'AV nodal re-entrant tachycardia (typical, slow–fast)', sc: { rhythm: 'avnrt', hr: 170, vaDelay: 55 }, note: 'Re-entry inside the AV node region: down the slow pathway (along the tricuspid vestibule into the node) and back up the fast pathway (to the top of Koch’s triangle). Each turn activates the ventricles through the His bundle and, almost at once, the atria from the septum, so the inverted P wave hides at the end of the QRS: a pseudo-r′ in V1 and a pseudo-S in II, III and aVF. Regular, narrow and fast (here 170/min).' },
  chb: { label: 'Complete heart block', sc: { rhythm: 'chb', hr: 38, atrialRate: 78, escape: 'junctional' }, note: 'Atria and ventricles beat independently: sinus P waves at 78/min, junctional escape at 38/min.' },
  vt_rvot: { label: 'Outflow-tract VT (RVOT)', sc: { rhythm: 'vt', hr: 170, vtSegs: [23] }, note: 'LBBB-like, inferior axis, late transition (Haqqani 2009).' },
  vt_apex: { label: 'Scar VT, LV apical exit', sc: { rhythm: 'vt', hr: 160, vtSegs: [16, 17] }, note: 'RBBB-like, superior axis, QS V4–V6 (Josephson & Callans 2005).' },
  vt_inf: { label: 'Scar VT, LV inferobasal exit', sc: { rhythm: 'vt', hr: 150, vtSegs: [4] }, note: 'Superior axis; positive precordial forces with posterobasal exit.' }
};
function loadDemo(k) {
  const d = DEMOS[k]; if (!d) return;
  S.rec = null; S.meas = null; S.interp = null; S.img = null; S.dig = null; S.pList = null; drawOverlay(); updatePSum();
  const sc = JSON.parse(JSON.stringify(d.sc));
  if (sc.vtSegs) { sc.focus = [firstInSegments(sc.vtSegs)]; setMarkers(sc.focus); } else setMarkers([]);
  runScenario(sc); buildTimeline(); S.t = 0; setStatus(d.label + ' — drag the seek bar or press play.');
}

// ---------------------------------------------------------------- transport
let lastT = 0;
function syncPlay() { $('#btn-play').textContent = S.playing ? '❚❚' : '►'; $('#btn-play').setAttribute('aria-label', S.playing ? 'Pause' : 'Play'); }
function frame(now) {
  const dt = Math.min(0.1, (now - lastT) / 1000); lastT = now;
  const TL = S.timeline;
  if (S.playing && TL) { S.t += dt * S.speed; if (S.t > TL.dur) S.t = 0; }
  if (TL) $('#seek').value = S.t;
  if (S.sim) updateColors(S.t);
  draw(); drawCursors();
  if (S.img && (S.playing || S._lastOv !== S.t)) { if (now - (S._ovT || 0) > 60) { drawOverlay(); S._ovT = now; S._lastOv = S.t; } }
  requestAnimationFrame(frame);
}

function bindUI() {
  $('#btn-play').onclick = () => { S.playing = !S.playing; syncPlay(); };
  const seek = $('#seek'); seek.step = 0.001;
  seek.addEventListener('input', () => { S.t = +seek.value; S.playing = false; syncPlay(); });
  const spd = $('#speed'); const setSp = () => { const v = Math.pow(10, +spd.value); S.speed = v; $('#speed-v').textContent = (v >= 0.1 ? v.toFixed(2) : v.toFixed(3)) + '×'; }; spd.addEventListener('input', setSp); setSp();
  
  $('#btn-back').onclick = () => { S.t = Math.max(0, S.t - 0.005); S.playing = false; syncPlay(); };
  $('#btn-fwd').onclick = () => { S.t = Math.min(S.timeline.dur, S.t + 0.005); S.playing = false; syncPlay(); };
  document.addEventListener('keydown', e => { if (e.target.tagName === 'INPUT' && e.target.type !== 'range') return; if (e.code === 'Space') { e.preventDefault(); S.playing = !S.playing; syncPlay(); } if (e.code === 'ArrowRight') { S.t = Math.min(S.timeline.dur, S.t + (e.shiftKey ? 0.05 : 0.005)); S.playing = false; syncPlay(); } if (e.code === 'ArrowLeft') { S.t = Math.max(0, S.t - (e.shiftKey ? 0.05 : 0.005)); S.playing = false; syncPlay(); } });
  // stripe click to seek
  $('#strip-cur').addEventListener('pointerdown', e => { const r = e.target.getBoundingClientRect(); S.t = (e.clientX - r.left) / r.width * S.timeline.dur; S.playing = false; syncPlay(); });
  $('#file').addEventListener('change', e => { const f = e.target.files[0]; if (f) { S.rowOverride = null; handleFile(f); } e.target.value = ''; });
  const dz = $('#drop'); ['dragover', 'dragenter'].forEach(ev => document.addEventListener(ev, e => { e.preventDefault(); dz.classList.add('on'); }));
  ['dragleave', 'drop'].forEach(ev => document.addEventListener(ev, e => { e.preventDefault(); if (ev === 'drop' || e.target === dz) dz.classList.remove('on'); }));
  document.addEventListener('drop', e => { const f = e.dataTransfer.files[0]; if (f) { S.rowOverride = null; handleFile(f); } });
  $('#sel-demo').onchange = e => { const v = e.target.value; if (!v) return; if (v.startsWith('sample:')) { const [, n] = v.split(':'); loadSample(n, e.target.selectedOptions[0].textContent.replace(/^Sample ECG — /, '')); } else { loadDemo(v); if (window.EKGShare) S.srcT = EKGShare.save({ kind: 'demo', value: v }); } };
  document.querySelectorAll('.tab').forEach(b => b.onclick = () => showTab(b.dataset.t));
  for (const id of ['#sel-layout', '#sel-speed']) $(id).onchange = () => { S.rowOverride = null; analyseImage(); };
  $('#btn-reanalyse').onclick = () => { S.rowOverride = null; analyseImage(); };
  $('#btn-pedit').onclick = () => { S.pEdit = !S.pEdit; $('#btn-pedit').setAttribute('aria-pressed', S.pEdit); $('#ecg-wrap').classList.toggle('pedit', S.pEdit); setStatus(S.pEdit ? 'Edit P waves: tap a ▼ marker to remove it, or tap the tracing where a P wave is to add one.' : 'P-wave editing off.'); };
  $('#btn-pauto').onclick = () => { S.pList = null; remeasure(); };
  $('#chk-trace').onchange = drawOverlay;
  document.querySelectorAll('input[name=mode]').forEach(r => r.onchange = () => { S.mode = r.value; });
  $('#t-cs').onchange = e => { S.showCS = e.target.checked; }; $('#t-purk').onchange = e => { S.showPurk = e.target.checked; };
  $('#t-lab').onchange = e => { S.labels = e.target.checked; };
  for (const id of ['m-hr', 'm-pr']) { $('#' + id).onchange = () => applyPanel(); $('#' + id).onkeydown = e => { if (e.key === 'Enter') e.target.blur(); }; }
  window.addEventListener('resize', () => { drawStrip(); drawCompare(); drawOverlay(); });
  overlayRowDrag();
  makeDispDraggable();
}
// the view-options panel can be dragged anywhere inside the 3D view (desktop layout); position is remembered
function makeDispDraggable() {
  const dp = $('#disp'), grip = dp && dp.querySelector('.disp-grip'), vp = $('#vp'); if (!grip) return;
  const floating = () => getComputedStyle(dp).position === 'absolute';
  const place = (l, t) => {
    const vr = vp.getBoundingClientRect();
    l = Math.max(0, Math.min(vr.width - dp.offsetWidth, l)); t = Math.max(0, Math.min(vr.height - dp.offsetHeight, t));
    dp.style.left = l + 'px'; dp.style.top = t + 'px'; dp.style.bottom = 'auto';
  };
  try { const p = JSON.parse(localStorage.getItem('conductionsim-disp') || 'null'); if (p && floating()) place(p.l, p.t); } catch (e) {}
  let d = null;
  grip.addEventListener('pointerdown', e => { if (!floating()) return; const r = dp.getBoundingClientRect(); d = { dx: e.clientX - r.left, dy: e.clientY - r.top }; grip.setPointerCapture(e.pointerId); e.preventDefault(); });
  grip.addEventListener('pointermove', e => { if (!d) return; const vr = vp.getBoundingClientRect(); place(e.clientX - vr.left - d.dx, e.clientY - vr.top - d.dy); });
  const end = () => { if (!d) return; d = null; try { localStorage.setItem('conductionsim-disp', JSON.stringify({ l: parseFloat(dp.style.left), t: parseFloat(dp.style.top) })); } catch (e) {} };
  grip.addEventListener('pointerup', end); grip.addEventListener('pointercancel', end);
  window.addEventListener('resize', () => { if (floating() && dp.style.top) place(parseFloat(dp.style.left), parseFloat(dp.style.top)); });
}
function applyPanel() { const sc = scenarioFromPanel(); const keep = !!S.rec; runScenario(sc, { keepTimeline: keep, fromPick: !!S.ectopic }); if (!keep) buildTimeline(); drawStrip(); }
function stepBeat(d) { const TL = S.timeline; if (!TL) return; const v = S.sim ? S.sim.vmin / 1000 : 0; const starts = TL.onsets.map(o => o - v - 0.02); let k = starts.findIndex(s => s > S.t + 1e-3); if (d > 0) S.t = k >= 0 ? starts[k] : starts[0]; else { k = (k < 0 ? starts.length : k) - 2; S.t = Math.max(0, starts[Math.max(0, k)]); } S.playing = false; syncPlay(); }

// ---------------------------------------------------------------- boot
async function boot() {
  try {
    setStatus('Loading heart model…');
    const A = await loadAssets();
    S.H = HE.create(A);
    calibrate();
    initGL(); bindUI();
    const q = new URLSearchParams(location.search).get('sample');
    if (q && /^[a-z0-9-]+$/.test(q)) { loadDemo('normal'); const o = $('#sel-demo').querySelector(`option[value="sample:${q}"]`); if (o) { $('#sel-demo').value = o.value; loadSample(q, o.textContent.replace(/^Sample ECG — /, '')); } }
    else if (!(await restoreShared())) { $('#sel-demo').value = 'normal'; loadDemo('normal'); }
    syncPlay();
    $('#loading').remove();
    requestAnimationFrame(t => { lastT = t; frame(t); });
  } catch (err) { console.error(err); setStatus('Failed to start: ' + err.message, true); const l = $('#loading'); if (l) l.textContent = 'The simulator could not start: ' + err.message + '. It needs a browser with WebGL (current Chrome, Edge, Firefox or Safari).'; }
}
// the EKG open on the other pages (same tab): a sample, an upload or a demonstration
async function restoreShared() {
  const s = window.EKGShare && EKGShare.read(); S.srcT = s ? s.t : 0; if (!s) return false;
  S.restoring = true;
  try {
    if (s.kind === 'demo' && DEMOS[s.value]) { $('#sel-demo').value = s.value; loadDemo(s.value); return true; }
    if (s.kind === 'sample' && /^[a-z0-9-]+$/.test(s.name)) { loadDemo('normal'); let o = $('#sel-demo').querySelector(`option[value="sample:${s.name}"]`); if (!o) { o = document.createElement('option'); o.value = 'sample:' + s.name; o.textContent = s.label || s.name; $('#sel-demo').appendChild(o); } $('#sel-demo').value = o.value; await loadSample(s.name, s.label || s.name); return true; }
    if (s.kind === 'upload' && s.img) { loadDemo('normal'); $('#sel-demo').value = ''; S.sampleName = null; S.rowOverride = null; traceNetReady(); S.img = await EKGShare.toCanvas(s.img); await analyseImage(); return true; }
  } catch (e) { console.warn('could not restore the shared EKG', e); } finally { S.restoring = false; }
  return false;
}
// back to this page from another one (back/forward cache): follow a change made there
addEventListener('pageshow', e => { if (!e.persisted || !S.H) return; const s = window.EKGShare && EKGShare.read(); if ((s ? s.t : 0) !== S.srcT) restoreShared(); });
document.addEventListener('DOMContentLoaded', boot);
})();
