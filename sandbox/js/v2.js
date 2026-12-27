(function () {
'use strict';
const $ = s => document.querySelector(s);
// theme follows the device: light or dark. Colours drawn in code are chosen once at start (LT ? light : dark);
// if the device switches while the page is open, it reloads (the last rhythm is restored) so everything repaints
const MQ_LIGHT = window.matchMedia ? matchMedia('(prefers-color-scheme: light)') : null, LT = !!(MQ_LIGHT && MQ_LIGHT.matches);
if (MQ_LIGHT) { const re = () => { try { sessionStorage.setItem('conductionsim-keep', '1'); } catch (e) {} location.reload(); }; MQ_LIGHT.addEventListener ? MQ_LIGHT.addEventListener('change', re) : MQ_LIGHT.addListener && MQ_LIGHT.addListener(re); }
const HE = window.HeartEngine, DG = window.ECGDigitizer, IP = window.ECGInterpret;
const LEADS = ['I', 'II', 'III', 'aVR', 'aVL', 'aVF', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'];
const S = { H: null, sim: null, scen: null, rec: null, meas: null, interp: null, t: 0, playing: true, speed: 0.1, mode: 'wave',
  showHeart: true, showCS: true, showPurk: true, transp: true, labels: false, clip: false, clipOff: 0, timeline: null, vtCands: [], pr0: 160, qt0: 380, img: null, dig: null,
  refSim: null, cond: null,
  lab: { open: false, vein: 'lat', pole: 'M2', rv: 'lsep', mode: 'off', ra: false, av: 120, vv: 0, lat: 0, geo: null, sug: null, sugKey: '' } };
window.__S = S; window.__G = () => G; window.__L = () => ({ labGeo, venousRoute, lowRAFocus, VEINS, POLES, pacedEcg });

// ---------------------------------------------------------------- assets
async function loadAssets() {
  const [hr, br] = await Promise.all([fetch('../assets/heart.json'), fetch('../assets/heart.bin')]);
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
let gl, cv3, progMesh, progPts, progTor, progBg, progRib, progLine, G = {};
const VS_MESH = `attribute vec3 p;attribute vec3 n;attribute vec3 c;attribute float g;uniform mat4 mvp;uniform mat4 mv;varying vec3 vn;varying vec3 vc;varying vec3 wp;varying vec3 vv;varying float vg;
void main(){gl_Position=mvp*vec4(p,1.);vn=(mv*vec4(n,0.)).xyz;vc=c;wp=p;vv=-(mv*vec4(p,1.)).xyz;vg=g;}`;
// studio look: key light from upper left-front, soft rim; myocardium glossy and nearly opaque, vessels clear glass
const FS_MESH = `precision mediump float;varying vec3 vn;varying vec3 vc;varying vec3 wp;varying vec3 vv;varying float vg;uniform float alpha;uniform vec4 clip;uniform float useClip;
void main(){ if(useClip>0.5 && dot(vec4(wp,1.),clip)>0.) discard; vec3 N=normalize(vn); vec3 V=normalize(vv); if(!gl_FrontFacing) N=-N;
 vec3 L=normalize(vec3(-.35,.6,.9)); float d=max(dot(N,L),0.); float r=pow(1.-max(dot(N,V),0.),2.2); float sp=pow(max(dot(reflect(-L,N),V),0.),36.);
 vec3 myo=vc*(.22+.88*d)+vc*r*.3+vec3(1.,.96,.88)*sp*.42;
 vec3 gls=vec3(.66,.72,.8)*(.34+.45*d)+vec3(.85,.9,.95)*r*.5+vec3(1.)*sp*.6;
 vec3 col=mix(myo,gls,vg); if(!gl_FrontFacing) col*=mix(.5,1.,vg); float a=mix(alpha+(1.-alpha)*r*.4, .1+.5*r+sp*.45, vg);
 gl_FragColor=vec4(col,a);}`;
const VS_BG = `attribute vec2 q;varying vec2 uv;void main(){uv=q*.5+.5;gl_Position=vec4(q,.9999,1.);}`;
// backdrop: charcoal studio sweep with a soft spotlight behind the heart, a floor band and fine grain
const FS_BG = `precision highp float;varying vec2 uv;uniform vec2 res;
float h(vec2 p){return fract(sin(dot(p,vec2(12.9898,78.233)))*43758.5453);}
float vn(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(h(i),h(i+vec2(1,0)),f.x),mix(h(i+vec2(0,1)),h(i+vec2(1,1)),f.x),f.y);}
float fbm(vec2 p){float v=0.,a=.5;for(int k=0;k<5;k++){v+=a*vn(p);p=p*2.03+vec2(1.7,9.2);a*=.5;}return v;}
// painted-canvas backdrop: a soft spotlight behind the heart, cloudy mottling on the wall, a floor of fine fabric grain
void main(){ float ar=res.x/res.y; vec2 p=uv-vec2(.5,.6); p.x*=ar; float r=length(p*vec2(.62,.9));
 vec3 c=mix(vec3(${LT ? '.93' : '.46'},${LT ? '.90' : '.13'},${LT ? '.74' : '.38'}),vec3(${LT ? '.976' : '.13'},${LT ? '.569' : '.03'},${LT ? '.80' : '.13'}),smoothstep(.02,${LT ? '.85' : '.8'},r));
 vec2 q=vec2(uv.x*ar,uv.y); float m=fbm(q*2.2)*.6+fbm(q*6.5+3.1)*.4; c*=${LT ? '.93' : '.62'}+${LT ? '.1' : '.78*m*m+.0'}*m;
 float fl=smoothstep(.215,.165,uv.y); vec2 f=vec2((uv.x-.5)*ar,(.2-uv.y)*3.);
 vec3 fc=mix(vec3(${LT ? '.886' : '.55'},${LT ? '.686' : '.12'},${LT ? '.87' : '.40'}),vec3(${LT ? '.93' : '.16'},${LT ? '.42' : '.03'},${LT ? '.74' : '.15'}),clamp(length(f*vec2(.9,1.))*1.15,0.,1.));
 float dep=1./max(.1,.26-uv.y); vec2 fq=vec2(uv.x*ar*dep*1.4,dep*.9);
 float fab=fbm(fq*6.)*.55+vn(fq*40.)*.45; fab=mix(.5,fab,smoothstep(.215,.09,uv.y)); fc*=${LT ? '.9' : '.6'}+${LT ? '.14' : '.75'}*fab;
 c=mix(c,fc,fl); c+=(h(gl_FragCoord.xy)-.5)*${LT ? '.025' : '.05'}; gl_FragColor=vec4(c,1.);}`;
// curves in the heart: shaded tubes, the swept surface and the heart-vector arrow. kf.x = sample index (shown once
// the beat reaches it); kf.y = 0 for tubes (dim until reached), > 0 for the swept surface (its alpha; hidden until reached)
const VS_RIB = `attribute vec3 p;attribute vec3 n;attribute vec3 c;attribute vec2 kf;uniform mat4 mvp;uniform mat4 mv;uniform float cur;
varying vec3 vn;varying vec3 vc;varying float va;
void main(){gl_Position=mvp*vec4(p,1.);vn=(mv*vec4(n,0.)).xyz;vc=c;float on=kf.x<=cur+.5?1.:0.;va=kf.y>0.?on*kf.y:mix(.22,1.,on);}`;
const FS_RIB = `precision mediump float;varying vec3 vn;varying vec3 vc;varying float va;
void main(){if(va<.01)discard;vec3 N=normalize(vn);float l=.42+.58*abs(N.z)+.25*pow(abs(N.z),24.);gl_FragColor=vec4(min(vc*l,1.),va);}`;
// plain coloured lines (the grid box behind the heart in Curves)
const VS_LINE = `attribute vec3 p;uniform mat4 mvp;void main(){gl_Position=mvp*vec4(p,1.);}`;
const FS_LINE = `precision mediump float;uniform vec4 col;void main(){gl_FragColor=col;}`;
const VS_PTS = `attribute vec3 p;attribute vec3 c;attribute float s;uniform mat4 mvp;uniform float scale;varying vec3 vc;
void main(){gl_Position=mvp*vec4(p,1.);gl_PointSize=max(1.5,s*scale/gl_Position.w);vc=c;}`;
const FS_PTS = `precision mediump float;varying vec3 vc;uniform float round;void main(){vec2 q=gl_PointCoord-.5; float r=dot(q,q); if(round>.5 && r>.25) discard; float sh=round>.5? (1.-r*1.6):1.; gl_FragColor=vec4(vc*sh,1.);}`;
const VS_TOR = `attribute vec3 p;attribute vec3 n;uniform mat4 mvp;uniform mat4 mv;varying vec3 vn;varying vec3 vv;
void main(){gl_Position=mvp*vec4(p,1.);vn=(mv*vec4(n,0.)).xyz;vv=-(mv*vec4(p,1.)).xyz;}`;
const FS_TOR = `precision mediump float;varying vec3 vn;varying vec3 vv;void main(){vec3 N=normalize(vn);vec3 V=normalize(vv);
 float f=1.-abs(dot(N,V)); float r=pow(f,3.2); gl_FragColor=vec4(vec3(${LT ? '.42' : '.98'},${LT ? '.07' : '.72'},${LT ? '.31' : '.9'})*(${LT ? '.7' : '.35'}+${LT ? '.3' : '.65'}*r), ${LT ? '.001' : '.002'}+${LT ? '.06' : '.05'}*r);}`;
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
  progMesh = mkProg(VS_MESH, FS_MESH); progPts = mkProg(VS_PTS, FS_PTS); progTor = mkProg(VS_TOR, FS_TOR); progRib = mkProg(VS_RIB, FS_RIB); progLine = mkProg(VS_LINE, FS_LINE); progBg = mkProg(VS_BG, FS_BG);
  G.bg = buf(new Float32Array([-1, -1, 3, -1, -1, 3]));
  const A = S.H.A, K = HE.K;
  const nv = A.sv.length / 3;
  const P = new Float32Array(nv * 3); for (let i = 0; i < nv * 3; i++) P[i] = A.sv[i] / 20 * K;
  // the four pulmonary-vein stubs end in closed domes: open each (a ~4.5 mm-radius hole at the tip) so the lumen of the
  // vein's entry into the LA shows through
  const holes = PV_SITES.map(s => s.p.map(x => x * K)), hr2 = (3.0 * K) ** 2;
  const inHole = v => holes.some(c => (P[3*v] - c[0]) ** 2 + (P[3*v+1] - c[1]) ** 2 + (P[3*v+2] - c[2]) ** 2 < hr2);
  const F = []; for (let f = 0; f < A.sf.length; f += 3) { const a = A.sf[f], b = A.sf[f + 1], c = A.sf[f + 2]; if (!(inHole(a) && inHole(b) && inHole(c))) F.push(a, b, c); }
  const Nn = new Float32Array(nv * 3);
  for (let f = 0; f < F.length; f += 3) {
    const a = F[f], b = F[f + 1], c = F[f + 2];
    const e1 = [P[3*b]-P[3*a], P[3*b+1]-P[3*a+1], P[3*b+2]-P[3*a+2]], e2 = [P[3*c]-P[3*a], P[3*c+1]-P[3*a+1], P[3*c+2]-P[3*a+2]];
    const n = cross(e1, e2); for (const v of [a, b, c]) { Nn[3*v] += n[0]; Nn[3*v+1] += n[1]; Nn[3*v+2] += n[2]; }
  }
  for (let i = 0; i < nv; i++) { const l = Math.hypot(Nn[3*i], Nn[3*i+1], Nn[3*i+2]) || 1; Nn[3*i] /= l; Nn[3*i+1] /= l; Nn[3*i+2] /= l; }
  G.nv = nv; G.P = P; G.F = F; G.Nrm = Nn;
  // myocardium and glass (vessel) triangles are drawn in separate passes: the myocardium as one shell (a depth pre-pass,
  // so nothing behind its nearest surface shows through), then the glass vessels over it
  const FM = [], FG = []; for (let f = 0; f < F.length; f += 3) ((A.snode[F[f]] >= 0 && A.snode[F[f + 1]] >= 0 && A.snode[F[f + 2]] >= 0) ? FM : FG).push(F[f], F[f + 1], F[f + 2]);
  G.mesh = { p: buf(P), n: buf(Nn), c: buf(new Float32Array(nv * 3)), i: buf(new Uint16Array(F), gl.ELEMENT_ARRAY_BUFFER), n_i: F.length,
    im: buf(new Uint16Array(FM), gl.ELEMENT_ARRAY_BUFFER), n_m: FM.length, ig: buf(new Uint16Array(FG), gl.ELEMENT_ARRAY_BUFFER), n_g: FG.length };
  G.colM = new Float32Array(nv * 3);
  { const gf = new Float32Array(nv); for (let v = 0; v < nv; v++) gf[v] = A.snode[v] < 0 ? 1 : 0; G.mesh.g = buf(gf); }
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
    for (let q = 0; q < n; q++) { const f = q / n; pts.push(pa[0]+(pb[0]-pa[0])*f, pa[1]+(pb[1]-pa[1])*f, pa[2]+(pb[2]-pa[2])*f); node.push(f < 0.5 ? a : b); size.push(cl >= 8 && cl !== 10 ? 0.9 : (cl === 1 ? 4.2 : 1.9)); cls.push(cl); }
  }
  // fast atrial pathways and nodes (SA)
  for (let k = 0; k < A.fast.length; k += 3) { const a = A.fast[k], b = A.fast[k + 1], pa = fpos(a), pb = fpos(b);
    const L = Math.hypot(pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2]), n = Math.max(1, Math.round(L / 1.6));
    for (let q = 0; q < n; q++) { const f = q / n; pts.push(pa[0] + (pb[0] - pa[0]) * f, pa[1] + (pb[1] - pa[1]) * f, pa[2] + (pb[2] - pa[2]) * f); node.push(-1 - (f < 0.5 ? a : b)); size.push(FAST_SIZE[A.fast[k + 2]] || 1.5); cls.push(FAST_CLS[A.fast[k + 2]] || 21); } }
  pts.push(H.pos[3*A.sa], H.pos[3*A.sa+1], H.pos[3*A.sa+2]); node.push(-1 - A.sa); size.push(4.6); cls.push(22);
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
  G.lead = { p: buf(new Float32Array(3)), c: buf(new Float32Array(3)), s: buf(new Float32Array(1)), n: 0 };
  buildTorso();
  G.cam = { yaw: 0.3, pitch: 0.08, dist: 315, target: [G.center[0], G.center[1] - 16, G.center[2]] };
  bindControls();
}


// a faint torso (edges only): the user-supplied male torso mesh (assets/torso.js), already placed in the heart's frame
// so the V1-V6 electrodes of the model sit on its skin
// mm (anatomic left, cephalad, anterior). The mesh was first fitted so V1-V6 lie on its skin; this lifts it so its
// suprasternal notch sits ~11.5 cm above V1/V2 (4th intercostal space). Midline stays where the fit put it: the
// heart's centre ~2 cm left of midline, its right border ~3.5 cm right, as on a chest CT.
const TORSO_SHIFT = [0, 37, 0];
function buildTorso() {
  const H = S.H, el = H.electrodes, Xm = H.Cv[0] - 35, zc = -5;
  const T = window.TORSO, dec = (b, Ty) => { const s = atob(b), u = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i); return new Ty(u.buffer); };
  const SH = TORSO_SHIFT;
  if (T) { const I = dec(T.i, Uint16Array), Pt = dec(T.p, Float32Array); for (let q = 0; q < Pt.length; q += 3) { Pt[q] += SH[0]; Pt[q + 1] += SH[1]; Pt[q + 2] += SH[2]; }
    G.tor = { p: buf(Pt), n: buf(dec(T.nm, Float32Array)), i: buf(I, gl.ELEMENT_ARRAY_BUFFER), n_i: I.length }; }
  // electrodes: small pale discs a few mm proud of the skin, each with its name
  const names = ['RA', 'LA', 'LL', 'V1', 'V2', 'V3', 'V4', 'V5', 'V6'], ep = [], ec = [], es = [];
  const outw = names.map(k => { const e = el[k]; return norm([e[0] - Xm, 0, e[2] - zc]); });
  G.elecPos = names.map((k, n) => { const e = el[k], o = outw[n]; return [e[0] + o[0] * 3, e[1], e[2] + o[2] * 3]; });   // where the EKG is computed from
  // each electrode a small flat disc lying on the skin (facing outward)
  { const T = [], R0 = 1.3, ns = 20;
    G.elecPos.forEach((c, n) => { const o = outw[n], t1 = norm(cross(o, [0, 1, 0])), t2 = cross(o, t1);
      for (let q = 0; q < ns; q++) { const a = q / ns * 2 * Math.PI, b2 = (q + 1) / ns * 2 * Math.PI, pt = an => [0, 1, 2].map(i => c[i] + R0 * (Math.cos(an) * t1[i] + Math.sin(an) * t2[i]));
        T.push(...c, ...pt(a), ...pt(b2)); } });
    G.elecDisc = { b: buf(new Float32Array(T)), n: T.length / 3 }; }
  G.elecPos.forEach(p => { ep.push(...p); ec.push((LT ? 0.85 : 1), (LT ? 0.1 : 0.8), (LT ? 0.52 : 0.92)); es.push(3.6); });
  G.elec = { p: buf(new Float32Array(ep)), c: buf(new Float32Array(ec)), s: buf(new Float32Array(es)), n: names.length };
  const box = $('#labels'); G.elecEls = names.map(t => { const d = document.createElement('div'); d.className = 'lab elab'; d.textContent = t; box.appendChild(d); return d; });
}
function cameraMats() {
  const w = cv3.clientWidth, h = cv3.clientHeight, dpr = Math.min(2, window.devicePixelRatio || 1);
  if (cv3.width !== Math.round(w * dpr) || cv3.height !== Math.round(h * dpr)) { cv3.width = Math.round(w * dpr); cv3.height = Math.round(h * dpr); }
  const c = G.cam, t = c.target;
  const eye = [t[0] + c.dist * Math.sin(c.yaw) * Math.cos(c.pitch), t[1] + c.dist * Math.sin(c.pitch), t[2] + c.dist * Math.cos(c.yaw) * Math.cos(c.pitch)];
  // tall, narrow screens: step back so the whole heart fits the width, and lift it above the 12-lead card
  let asp = w / h, fit = asp < 0.9 ? Math.min(2, 0.76 / asp) : 1, lift = asp < 0.9 ? 0.1 : 0, P8 = 0;
  // phones: centre the heart in the free space between the top buttons and whatever sits below it (the rhythm bar, or a
  // module sheet), and size it to that space. With Waves open the rhythm bar and 12-lead strip sit on top of the sheet.
  if (LAND.matches) {
    // phones held sideways: centre the heart in the left column, between the header and the rhythm bar, and size it to fit
    const B = document.body, wv = $('#waves:not([hidden])'), wvh = wv ? wv.offsetHeight + 6 : 0;
    if (G.lay !== 'L' + wvh) { G.lay = 'L' + wvh; B.style.setProperty('--wvh', wvh + 'px'); }
    const col = document.querySelector('#curves:not([hidden]),#lab:not([hidden]),#ekg-card:not([hidden])'), bar = $('#ekg-pick');
    const right = col && col.offsetWidth ? col.getBoundingClientRect().left : w * 0.5, cw = Math.max(80, right - 8);
    const top = 40, bot = bar ? Math.min(h, bar.getBoundingClientRect().top) - 4 : h, fv = Math.max(0.3, (bot - top) / h), fh = cw / w;
    lift = 1 - (top + bot) / h - 0.04;
    fit = Math.max(0.8 / fv, 0.66 * h / (fh * w));
    P8 = 1 - (cw / 2 + 4) * 2 / w;   // NDC shift of the column's centre to the left
  } else if (PHONE.matches) {
    const B = document.body, sh = document.querySelector('#curves:not([hidden]),#lab:not([hidden]),#waves:not([hidden])'), sH = sh ? sh.offsetHeight : 0;
    const wv = !!(sh && (sh.id === 'waves' || sh.classList.contains('min'))),   // the rhythm bar rides on Waves or a minimised sheet
      card = $('#ekg-card'), cH = card && !card.hidden ? card.offsetHeight : 0;
    B.classList.toggle('sheet-wv', wv);
    if (G.lay !== sH + '|' + cH) { G.lay = sH + '|' + cH; B.style.setProperty('--sh', sH + 'px'); B.style.setProperty('--ch', cH + 'px'); }
    const bar = $('#ekg-pick'), top = 50;
    let bot = h; if (sH > 40 && !wv) bot = Math.min(h, sh.getBoundingClientRect().top); else if (bar) bot = Math.min(bot, bar.getBoundingClientRect().top);   // measured on screen: iOS Safari's canvas can run under its toolbar   // Curves / Lead Lab: the bar is tucked away
    bot -= 6; const free = Math.max(0.22, (bot - top) / h);
    lift = 1 - (top + bot) / h - 0.06;   // NDC height of the middle of the free space (the target sits a little below the heart's centre)
    fit = Math.max(asp < 0.9 ? Math.min(2.2, 0.8 / asp) : 1, 0.64 / free);
  }
  if (fit !== 1) for (let k = 0; k < 3; k++) eye[k] = t[k] + (eye[k] - t[k]) * fit;
  const V = M4.look(eye, t, [0, 1, 0]), P = M4.persp(0.62, w / h, 5, 4000);
  if (lift) P[9] -= lift;
  if (P8) P[8] += P8;
  return { V, P, MVP: M4.mul(P, V), eye, w, h, dpr };
}

// ---------------------------------------------------------------- colours
function hsv(h, s, v) { const f = (n, k = (n + h * 6) % 6) => v - v * s * Math.max(Math.min(k, 4 - k, 1), 0); return [f(5), f(3), f(1)]; }
const REST = [0.46, 0.15, 0.19], REST_A = [0.5, 0.21, 0.22];
// one palette for the whole page: Space Indigo #2B2D42, Tomato #F06543, Royal Gold #FFE066, Light Blue #A0CED9, Celadon #ADF7B6
// (cream, amber, slate: lighter / in-between tints of the same five)
// sandbox cotton candy: #F991CC #E2AFDE #D3C2CE #D3D2C7 #E2E1B9, with plum #6a1250 text and hot pink #d81b84 accents (light),
// on a deep plum ground #240a22 (dark)
const PAL = LT ? { cream: [1, 0.98, 0.86], gold: [0.42, 0.07, 0.31], amber: [0.85, 0.1, 0.52], coral: [0.42, 0.07, 0.31], sage: [0.886, 0.882, 0.725], teal: [0.85, 0.1, 0.52], navy: [0.59, 0.22, 0.47] } : { cream: [1, 0.96, 0.98], gold: [0.976, 0.569, 0.8], amber: [0.95, 0.25, 0.62], coral: [0.55, 0.18, 0.45], sage: [0.886, 0.882, 0.725], teal: [0.93, 0.22, 0.6], navy: [0.7, 0.4, 0.66] };
// maps: the traditional rainbow, red -> orange -> yellow -> green -> blue -> indigo -> violet
const ROYGBIV = [[0.9, 0.1, 0.1], [1, 0.5, 0.05], [1, 0.88, 0.1], [0.15, 0.75, 0.25], [0.15, 0.45, 0.95], [0.29, 0.15, 0.65], [0.6, 0.25, 0.85]];
const RAMP_ACT = ROYGBIV;                    // early (red) -> late (violet), as on clinical activation maps
const RAMP_REP = ROYGBIV;                    // short (red) -> long (violet) recovery
const RAMP_CV = ROYGBIV;                     // slow (red) -> fast (violet)
function ramp(R, f, band) { f = Math.max(0, Math.min(1, f)) * (R.length - 1); const k = Math.min(R.length - 2, Math.floor(f)), u = f - k, a = R[k], b = R[k + 1], m = band || 1;
  return [(a[0] + (b[0] - a[0]) * u) * m, (a[1] + (b[1] - a[1]) * u) * m, (a[2] + (b[2] - a[2]) * u) * m]; }
const REP_A_TOP = 0.36, REP_V_BOT = 0.5;   // ROYGBIV positions: atria up to yellow, ventricles from green
// recovery-time range of each chamber for the current simulation (5th-95th percentile, so stray nodes don't stretch it)
function repRanges() {
  const sim = S.sim; if (sim._rep) return sim._rep;
  const A = S.H.A, N = S.H.N, atA = sim.atAtr, a = [], v = [];
  for (let i = 0; i < N; i++) { if (A.typ[i] >= 4) { const r = atA && isFinite(atA[i]) ? atA[i] + 150 : sim.rt[i]; if (isFinite(r)) a.push(r); } else if (isFinite(sim.rt[i])) v.push(sim.rt[i]); }
  const pc = (x, q) => { if (!x.length) return 0; x.sort((m, n) => m - n); return x[Math.min(x.length - 1, Math.floor(q * x.length))]; };
  return (sim._rep = { a0: pc(a, 0.05), a1: Math.max(pc(a, 0.05) + 10, pc(a, 0.95)), v0: pc(v, 0.05), v1: Math.max(pc(v, 0.05) + 10, pc(v, 0.95)) });
}
function stateColor(tau, at, rt, atrial, out, o) {
  if (!isFinite(at)) { if (atrial && S.sim && S.sim.pace) { out[o] = REST_A[0]; out[o+1] = REST_A[1]; out[o+2] = REST_A[2]; } else { out[o] = 0.33; out[o+1] = 0.33; out[o+2] = 0.36; } return; }
  const base = atrial ? REST_A : REST;
  if (S.mode === 'act') { // isochronal activation map
    const span = atrial ? Math.max(1, S.sim.amax - S.sim.amin) : Math.max(1, S.sim.vmax - S.sim.vmin);
    const t0 = atrial ? S.sim.amin : S.sim.vmin;
    let f = (at - t0) / span; f = Math.max(0, Math.min(1, f));
    const band = (Math.floor((at - t0) / 10) % 2) ? 0.88 : 1;
    const c = ramp(RAMP_ACT, f, band);
    const shown = tau >= at ? 1 : 0.28;
    out[o] = c[0] * shown + base[0] * (1 - shown); out[o+1] = c[1] * shown + base[1] * (1 - shown); out[o+2] = c[2] * shown + base[2] * (1 - shown); return;
  }
  if (S.mode === 'rep') {
    // atria and ventricles recover far apart in time, so each gets its own range and its own part of the rainbow:
    // atria red -> yellow, ventricles green -> violet (a gap between, so the two never read as one event)
    const Rg = repRanges(), [r0, r1, f0, f1] = atrial ? [Rg.a0, Rg.a1, 0, REP_A_TOP] : [Rg.v0, Rg.v1, REP_V_BOT, 1];
    let f = f0 + (f1 - f0) * Math.max(0, Math.min(1, (rt - r0) / Math.max(1, r1 - r0)));
    const c = ramp(RAMP_REP, f); const shown = tau >= rt ? 1 : 0.35;
    out[o] = c[0] * shown + base[0] * (1 - shown); out[o+1] = c[1] * shown + base[1] * (1 - shown); out[o+2] = c[2] * shown + base[2] * (1 - shown); return;
  }
  const d = tau - at;
  let r, g, b;
  if (d < 0 || tau > rt + 60) { r = base[0]; g = base[1]; b = base[2]; }
  else if (d < 12) { [r, g, b] = ramp([PAL.cream, [0.62, 0.93, 0.88]], d / 12); }                                 // wavefront: pale mint
  else if (tau < rt - 30) { [r, g, b] = ramp([[0.62, 0.93, 0.88], [0.4, 0.82, 0.8]], Math.min(1, (d - 12) / 70)); } // plateau: Royal Gold
  else { [r, g, b] = ramp([[0.4, 0.82, 0.8], PAL.amber, PAL.coral, base], Math.min(1, (tau - (rt - 30)) / 90)); } // recovery: Tomato -> rest
  out[o] = r; out[o+1] = g; out[o+2] = b;
}
// conduction map. Paced: each ventricular node coloured by the wavefront that reached it first (intrinsic, RV lead,
// LV lead), 10 ms isochrone bands, the collision (fusion) line in white. Otherwise: local conduction velocity
// 1/|grad AT| on a log scale, slow (rosewood) -> working myocardium (tan) -> fast (sage).
const ORIG_HI = [[0.702, 0.604, 0.671], LT ? [0.478, 0.31, 0.816] : [0.6, 0.45, 0.95], PAL.teal];   // intrinsic, RV lead, LV lead
function cvRamp(f, out, o) { const c = ramp(RAMP_CV, f); out[o] = c[0]; out[o+1] = c[1]; out[o+2] = c[2]; }
const cvF = v => Math.log(Math.max(0.1, v) / 0.15) / Math.log(2.5 / 0.15);
function condColor(i, tau, atrial, out, o) {
  const C = S.cond, sim = S.sim, at = atrial && sim.atAtr ? sim.atAtr[i] : sim.at[i], base = atrial ? REST_A : REST;
  if (!isFinite(at)) { const q = atrial && sim.pace ? REST_A : [0.33, 0.33, 0.36]; out[o] = q[0]; out[o+1] = q[1]; out[o+2] = q[2]; return; }   // unpaced atria at rest
  let c;
  if (C.origin && !atrial) {
    const band = (Math.floor((at - sim.vmin) / 10) % 2) ? 0.8 : 1, k = C.origin[i];
    c = C.edge[i] ? PAL.cream : ORIG_HI[k].map(v => v * band);
  } else { c = [0, 0, 0]; cvRamp(cvF(C.cv[i]), c, 0); }
  const shown = tau >= at ? 1 : 0.3;
  out[o] = c[0] * shown + base[0] * (1 - shown); out[o+1] = c[1] * shown + base[1] * (1 - shown); out[o+2] = c[2] * shown + base[2] * (1 - shown);
}
// atrial preferential pathways (asset kinds, Tretter et al. 2026): 1 Bachmann, 2 terminal crest, 3 precaval band,
// 4 slow pathway (vestibule / isthmus), 5 fast pathway (superior rim -> buttress), 6 posterior interatrial route, 8 pectinates
const FAST_CLS = { 1: 20, 2: 21, 3: 21, 4: 24, 5: 23, 6: 25, 8: 21 }, FAST_SIZE = { 8: 0.9, 6: 1.15 };
const CS_COL = LT ? { 1: [0.421, 0.048, 0.439], 2: [0.394, 0.031, 0.448], 3: [0.448, 0.054, 0.460], 4: [0.425, 0.030, 0.495], 5: [0.438, 0.030, 0.512], 6: [0.480, 0.045, 0.530], 7: [0.430, 0.030, 0.502], 8: [0.455, 0.060, 0.453], 9: [0.475, 0.045, 0.523], 10: [0.448, 0.054, 0.460], 20: [0.477, 0.066, 0.467], 21: [0.525, 0.084, 0.484], 22: [0.477, 0.066, 0.467], 23: [0.545, 0.090, 0.495], 24: [0.421, 0.048, 0.439], 25: [0.509, 0.078, 0.478] } : { 1: [1.000, 0.817, 0.781], 2: [1.000, 0.877, 0.825], 3: [1.000, 0.772, 0.746], 4: [0.810, 0.255, 0.759], 5: [0.860, 0.330, 0.781], 6: [0.920, 0.442, 0.792], 7: [0.880, 0.367, 0.781], 8: [1.000, 0.795, 0.759], 9: [0.940, 0.518, 0.798], 10: [1.000, 0.772, 0.746], 20: [1.000, 0.892, 0.853], 21: [1.000, 0.840, 0.825], 22: [1.000, 0.892, 0.863], 23: [1.000, 0.742, 0.798], 24: [1.000, 0.817, 0.781], 25: [1.000, 0.855, 0.836] }; // right-sided paths Pistachio, left-sided Kelly/Mint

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
  const still = S.cv.open && S.mode === 'wave';
  const nodeCol = (i, out, o) => {
    const atrial = A.typ[i] >= 4;
    if (still) { const c = atrial ? REST_A : REST; out[o] = c[0]; out[o+1] = c[1]; out[o+2] = c[2]; return; }
    if (atrial && fl) { flutterColor(t, fl[i], flCL, out, o); return; }
    if (atrial && af) { afColor(i, t, out, o); return; }
    if (S.mode === 'cond' && S.cond) { condColor(i, atrial ? ta : tv, atrial, out, o); return; }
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
    let k = 0.8;
    if (still || ((af || fl) && nd < 0)) k = 0.8;
    else if (isFinite(a)) { const d = tau - a; if (d >= 0 && d < 25) k = 1.25 - d / 25 * 0.35; else if (d >= 25 && d < 200) k = 0.85; }
    if (!still && cl === 1 && isFinite(a) && tau >= a - S.sim.avnDelay && tau < a) k = 0.9 + 0.5 * Math.sin(tau * 0.15) ** 2; // AV-nodal delay glow
    G.csCol[3*q] = Math.min(1, base[0] * k + (k > 1 ? 0.25 : 0)); G.csCol[3*q+1] = Math.min(1, base[1] * k + (k > 1 ? 0.25 : 0)); G.csCol[3*q+2] = Math.min(1, base[2] * k + (k > 1 ? 0.2 : 0));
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
  gl.disable(gl.DEPTH_TEST); gl.useProgram(progBg); gl.uniform2f(gl.getUniformLocation(progBg, 'res'), cv3.width, cv3.height);
  attr(progBg, 'q', G.bg, 2); gl.drawArrays(gl.TRIANGLES, 0, 3); { const l = gl.getAttribLocation(progBg, 'q'); gl.disableVertexAttribArray(l); }
  gl.enable(gl.DEPTH_TEST);
  const clip = clipPlane();
  // points (conduction system, cut voxels, markers)
  gl.useProgram(progPts);
  gl.uniformMatrix4fv(gl.getUniformLocation(progPts, 'mvp'), false, C.MVP);
  gl.uniform1f(gl.getUniformLocation(progPts, 'scale'), C.h * C.dpr * 0.8 / 0.62);
  gl.uniform1f(gl.getUniformLocation(progPts, 'round'), 1);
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
  if (G.lead.n && !S.showCS) { attr(progPts, 'p', G.lead.p, 3); attr(progPts, 'c', G.lead.c, 3); attr(progPts, 's', G.lead.s, 1); gl.drawArrays(gl.POINTS, 0, G.lead.n); }
  if (G.mark.n) { attr(progPts, 'p', G.mark.p, 3); attr(progPts, 'c', G.mark.c, 3); attr(progPts, 's', G.mark.s, 1); gl.disable(gl.DEPTH_TEST); gl.drawArrays(gl.POINTS, 0, G.mark.n); gl.enable(gl.DEPTH_TEST); }
  if (S.cv.open && S.cv.inHeart && G.cage) {   // grid box behind the heart (Curves)
    const K = G.cage; gl.useProgram(progLine); gl.uniformMatrix4fv(gl.getUniformLocation(progLine, 'mvp'), false, C.MVP);
    gl.uniform4fv(gl.getUniformLocation(progLine, 'col'), CV_COL.grid); attr(progLine, 'p', K.b, 3);
    gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false);
    const rel = sub(C.eye, K.C);
    for (const f of K.faces) { const d = dot(K.E[f.k], rel); if (f.sg === (d > 0 ? -1 : 1)) gl.drawArrays(gl.LINES, f.start, f.count); }
    gl.depthMask(true); gl.disable(gl.BLEND);
  }
  // heart surface (Layers: Heart)
  if (S.showHeart) {
  gl.useProgram(progMesh);
  gl.uniformMatrix4fv(gl.getUniformLocation(progMesh, 'mvp'), false, C.MVP);
  gl.uniformMatrix4fv(gl.getUniformLocation(progMesh, 'mv'), false, C.V);
  gl.uniform4fv(gl.getUniformLocation(progMesh, 'clip'), clip);
  gl.uniform1f(gl.getUniformLocation(progMesh, 'useClip'), S.clip ? 1 : 0);
  const alpha = S.cv.open && S.cv.inHeart ? 0.45 : S.mode === 'wave' ? 0.8 : 0.86;
  gl.uniform1f(gl.getUniformLocation(progMesh, 'alpha'), alpha);
  attr(progMesh, 'p', G.mesh.p, 3); attr(progMesh, 'n', G.mesh.n, 3); attr(progMesh, 'c', G.mesh.c, 3); attr(progMesh, 'g', G.mesh.g, 1);
  if (S.transp) {
    // 1) myocardium depth only, both faces (inside walls show through the PV openings and a cut); 2) its colour, nearest
    // surface only; 3) glass vessels over it, back faces culled, not writing depth
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, G.mesh.im); gl.disable(gl.CULL_FACE);
    gl.colorMask(false, false, false, false); gl.drawElements(gl.TRIANGLES, G.mesh.n_m, gl.UNSIGNED_SHORT, 0); gl.colorMask(true, true, true, true);
    gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false); gl.depthFunc(gl.LEQUAL);
    gl.drawElements(gl.TRIANGLES, G.mesh.n_m, gl.UNSIGNED_SHORT, 0); gl.depthFunc(gl.LESS);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, G.mesh.ig); gl.enable(gl.CULL_FACE); gl.cullFace(gl.BACK);
    gl.drawElements(gl.TRIANGLES, G.mesh.n_g, gl.UNSIGNED_SHORT, 0);
  } else { gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, G.mesh.i); gl.disable(gl.BLEND); gl.disable(gl.CULL_FACE); gl.drawElements(gl.TRIANGLES, G.mesh.n_i, gl.UNSIGNED_SHORT, 0); }
  gl.depthMask(true); gl.disable(gl.BLEND); gl.disable(gl.CULL_FACE);
  { const l = gl.getAttribLocation(progMesh, 'g'); if (l >= 0) gl.disableVertexAttribArray(l); }
  }
  if (S.showCS || S.showPurk) {   // conduction system over the translucent wall; the main system (bundles, atrial
    // pathways) and the Purkinje fibres each follow their own box (Purkinje points are stored last, from csMainN on)
    gl.useProgram(progPts);
    gl.uniformMatrix4fv(gl.getUniformLocation(progPts, 'mvp'), false, C.MVP);
    gl.uniform1f(gl.getUniformLocation(progPts, 'scale'), C.h * C.dpr * 0.8 / 0.62);
    gl.uniform1f(gl.getUniformLocation(progPts, 'round'), 1);
    attr(progPts, 'p', G.cs.p, 3); attr(progPts, 'c', G.cs.c, 3); attr(progPts, 's', G.cs.s, 1);
    gl.disable(gl.DEPTH_TEST); const m0 = G.csMainN || G.cs.n; if (S.showCS) gl.drawArrays(gl.POINTS, 0, m0); if (S.showPurk && G.cs.n > m0) gl.drawArrays(gl.POINTS, m0, G.cs.n - m0); gl.enable(gl.DEPTH_TEST);
    if (G.lead.n) { attr(progPts, 'p', G.lead.p, 3); attr(progPts, 'c', G.lead.c, 3); attr(progPts, 's', G.lead.s, 1); gl.drawArrays(gl.POINTS, 0, G.lead.n); }
  }
  if (S.cv.open && S.cv.inHeart && G.rib && (G.rib.tube.cnt || G.rib.axes.cnt)) {   // orthogonal curves and the heart vector, inside the ventricles
    gl.clear(gl.DEPTH_BUFFER_BIT); gl.useProgram(progRib);
    gl.uniformMatrix4fv(gl.getUniformLocation(progRib, 'mvp'), false, C.MVP); gl.uniformMatrix4fv(gl.getUniformLocation(progRib, 'mv'), false, C.V);
    gl.uniform1f(gl.getUniformLocation(progRib, 'cur'), G.rib.cur == null ? 1e9 : G.rib.cur);
    const drawR = o => { if (!o.cnt) return; attr(progRib, 'p', o.p, 3); attr(progRib, 'n', o.n, 3); attr(progRib, 'c', o.c, 3); attr(progRib, 'kf', o.k, 2); gl.drawArrays(gl.TRIANGLES, 0, o.cnt); };
    gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
    drawR(G.rib.axes); drawR(G.rib.tube); drawR(G.rib.time); drawR(G.rib.arrow);
    gl.depthMask(false); drawR(G.rib.fan); gl.depthMask(true); gl.disable(gl.BLEND);
    for (const nm of ['n', 'c', 'kf']) { const l = gl.getAttribLocation(progRib, nm); if (l >= 0) gl.disableVertexAttribArray(l); }
  }
  // circuit / trigger overlays drawn over the heart surface: flutter ring always visible, PV ostia rings only where facing
  if ((G.flr && G.flr.n) || (G.pvr && G.pvr.n)) {
    gl.useProgram(progPts);
    gl.uniformMatrix4fv(gl.getUniformLocation(progPts, 'mvp'), false, C.MVP);
    gl.uniform1f(gl.getUniformLocation(progPts, 'scale'), C.h * C.dpr * 0.8 / 0.62);
    gl.uniform1f(gl.getUniformLocation(progPts, 'round'), 1);
    if (G.flr && G.flr.n) { attr(progPts, 'p', G.flr.p, 3); attr(progPts, 'c', G.flr.c, 3); attr(progPts, 's', G.flr.s, 1); gl.disable(gl.DEPTH_TEST); gl.drawArrays(gl.POINTS, 0, G.flr.n); gl.enable(gl.DEPTH_TEST); }
    if (G.pvr && G.pvr.n) { attr(progPts, 'p', G.pvr.p, 3); attr(progPts, 'c', G.pvr.c, 3); attr(progPts, 's', G.pvr.s, 1); gl.drawArrays(gl.POINTS, 0, G.pvr.n); }
  }
  if (S.showTorso && G.tor) {   // torso off until asked for
    gl.useProgram(progTor);
    gl.uniformMatrix4fv(gl.getUniformLocation(progTor, 'mvp'), false, C.MVP); gl.uniformMatrix4fv(gl.getUniformLocation(progTor, 'mv'), false, C.V);
    attr(progTor, 'p', G.tor.p, 3); attr(progTor, 'n', G.tor.n, 3); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, G.tor.i);
    gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false);
    gl.drawElements(gl.TRIANGLES, G.tor.n_i, gl.UNSIGNED_SHORT, 0);
    gl.depthMask(true); gl.disable(gl.BLEND);
    { const l = gl.getAttribLocation(progTor, 'n'); if (l >= 0) gl.disableVertexAttribArray(l); }
  }
  const showE = !!S.showElec && G.elec;   // electrodes are off until asked for
  if (showE && G.elecDisc) {   // flat discs on the skin
    gl.useProgram(progLine); gl.uniformMatrix4fv(gl.getUniformLocation(progLine, 'mvp'), false, C.MVP);
    gl.uniform4fv(gl.getUniformLocation(progLine, 'col'), LT ? [0.42, 0.07, 0.31, 1] : [1, 0.9, 0.96, 1]);
    attr(progLine, 'p', G.elecDisc.b, 3); gl.drawArrays(gl.TRIANGLES, 0, G.elecDisc.n);
  }
  if (G.elecEls) G.elecPos.forEach((p, k) => { const el = G.elecEls[k]; if (!showE) { el.style.display = 'none'; return; }
    const m = C.MVP; const x = m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12], y = m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13], w = m[3]*p[0]+m[7]*p[1]+m[11]*p[2]+m[15];
    const X = (x / w * 0.5 + 0.5) * C.w, Y = (-y / w * 0.5 + 0.5) * C.h; if (w <= 0 || X < -40 || X > C.w + 40 || Y < -40 || Y > C.h + 40) { el.style.display = 'none'; return; }
    el.style.display = 'block'; el.style.left = X + 'px'; el.style.top = Y + 'px'; });
  if (G.venEls && G.venLab) G.venLab.forEach(([, p], k) => { const el = G.venEls[k]; if (!el) return; if (!S.lab.open || !S.labels) { el.style.display = 'none'; return; }
    const m = C.MVP, x = m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12], y = m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13], w = m[3]*p[0]+m[7]*p[1]+m[11]*p[2]+m[15];
    if (w <= 0) { el.style.display = 'none'; return; } el.style.display = 'block'; el.style.left = ((x / w * 0.5 + 0.5) * C.w) + 'px'; el.style.top = ((-y / w * 0.5 + 0.5) * C.h) + 'px'; });
  if (G.axEls) G.axLab.forEach(([p], k) => { const el = G.axEls[k]; if (!el) return; if (!(S.cv.open && S.cv.inHeart)) { el.style.display = 'none'; return; }
    const m = C.MVP; const x = m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12], y = m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13], w = m[3]*p[0]+m[7]*p[1]+m[11]*p[2]+m[15];
    if (w <= 0) { el.style.display = 'none'; return; } el.style.display = 'block'; el.style.left = ((x / w * 0.5 + 0.5) * C.w) + 'px'; el.style.top = ((-y / w * 0.5 + 0.5) * C.h) + 'px'; });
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
  cv3.addEventListener('wheel', e => { e.preventDefault(); G.cam.dist = Math.max(70, Math.min(950, G.cam.dist * Math.exp(e.deltaY * 0.001))); }, { passive: false });
  // pinch
  const tp = new Map(); let pd = 0;
  cv3.addEventListener('touchstart', e => { if (e.touches.length === 2) pd = Math.hypot(e.touches[0].clientX - e.touches[1].clientX, e.touches[0].clientY - e.touches[1].clientY); }, { passive: true });
  cv3.addEventListener('touchmove', e => { if (e.touches.length === 2) { const d = Math.hypot(e.touches[0].clientX - e.touches[1].clientX, e.touches[0].clientY - e.touches[1].clientY); if (pd) G.cam.dist = Math.max(70, Math.min(950, G.cam.dist * pd / d)); pd = d; } }, { passive: true });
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
  S.qtBase = measureQT(r0); // model QT with default APD, measured on its own EKG as a reader would (tangent method)
  // gain: normal lead II R ≈ 1.0 mV
  let mx = 0; const L = r0.ecg.leads.II; for (let b = Math.floor(r0.vmin); b < r0.vmax + 10; b++) mx = Math.max(mx, Math.abs(L[b]));
  H.gain = 1.0 / (mx || 1);
}

// QT of a simulated beat, read the way a person reads it: QRS onset to where the tangent on the steepest T-wave
// downslope meets the baseline, in II and V5 (the longer of the two)
function measureQT(sim) {
  let best = 0;
  for (const l of ['II', 'V5']) { const L = sim.ecg.leads[l]; if (!L) continue; let tp = 0, ti = 0;
    for (let t = Math.round(sim.vmax) + 60; t < L.length - 3; t++) if (Math.abs(L[t]) > Math.abs(tp)) { tp = L[t]; ti = t; }
    if (!tp) continue; const sg = Math.sign(tp); let ms = 0, mi = ti;
    for (let t = ti; t < L.length - 3; t++) { const d = (L[t + 2] - L[t - 2]) / 4 * sg; if (d < ms) { ms = d; mi = t; } }
    if (ms < 0) best = Math.max(best, mi - L[mi] * sg / ms - sim.vmin); }
  return best || (sim.rmax + 25 - sim.vmin);
}
function toEngine(sc) {
  const conducted = ['af', 'sinus', 'afl', 'wenck', 'mobitz2', 'avb2', 'pac'];
  const e = { rhythm: conducted.includes(sc.rhythm) ? 'sinus' : sc.rhythm, blocks: sc.blocks || {}, myoCV: sc.myoCV, septSlow: sc.septSlow, lvSlow: sc.lvSlow, focus: sc.focus };
  const pr = sc.pr || 160; e.avnDelay = Math.max(15, pr - S.prBase);
  if (sc.rhythm === 'atrial' && !(e.focus && e.focus.length)) e.focus = [sc.atrialFocus === 'lowRA' ? lowRAFocus() : S.H.A.sa];
  if (sc.rhythm === 'junctional') { e.rhythm = 'chb'; const his = S.H.N + 3; e.focus = [his]; }
  if (sc.rhythm === 'avnrt') e.vaDelay = sc.vaDelay;
  if (sc.rhythm === 'chb' && !(e.focus && e.focus.length)) e.focus = sc.escape === 'ventricular' ? [firstInSegments([22])] : [S.H.N + 3]; // escape focus
  const rr = 60000 / (sc.hr || 70);
  // QT follows the rate as in healthy adults (Framingham: QT = 400 ms - 0.154·(1000 - RR), QTc 400 at 60/min), so
  // Fridericia QTc stays near 400 across rates; a measured QT (upload) wins
  const qt = sc.qt || 400 - 0.154 * (1000 - rr);
  e.repol = { apdV: Math.max(150, 270 + (qt - S.qtBase)) };
  // atrial APD shortens with rate: the Ta wave lasts ~310 ms in AV block at atrial rates near 75/min and ~240 ms in
  // sinus tachycardia at ~110/min, with its peak ~170 ms after the end of P (Bhardwaj et al. 2026, their ref. 27)
  if (!['af', 'afl'].includes(sc.rhythm)) { const ar = sc.atrialRate || sc.hr || 70; e.repol.apdA = Math.max(150, Math.min(260, 240 - 1.8 * (ar - 75))); }
  e.retro = sc.retro;
  if (sc.vScale) e.vScale = sc.vScale;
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
  const pace = labPace(e);
  S.refSim = null; S.scenTL = null;
  // complete heart block, paced: the device tracks the sinus P waves (VDD), so the ventricles follow the atria and
  // the escape rhythm is overdriven; AV conduction stays blocked
  let eP = e;
  if (pace) { const t = trackedEngine(sc, e); eP = t.e; if (t.tl) S.scenTL = t.tl; }
  const det = S.detail && !S.ectopic && S.detail.key === detailKey(sc);
  if (pace) { S.refSim = HE.simulate(S.H, e); if (det) applyDetail(S.refSim, true); S.refSim.avnDelay = e.avnDelay; eP = Object.assign({}, eP, { pace });
    // LBBAP paces beyond the left-bundle trunk: no retrograde conduction up it to the His bundle and right bundle
    if (lbbapOn()) eP.blocks = Object.assign({}, eP.blocks, { LBB: 1 }); }
  S.sim = HE.simulate(S.H, eP);
  if (det) applyDetail(S.sim, !pace);
  S.sim.avnDelay = e.avnDelay; S.sim.pace = pace;
  if (pace) addSpikes(S.sim, pace);
  computeCond(eP, pace);
  // a conducted beat supplies the P-wave shape for rhythms whose own model beat has none (dissociated, escape)
  if (!S.simP || S.simPkey !== S.prBase) { S.simP = HE.simulate(S.H, { rhythm: 'sinus', blocks: {}, avnDelay: 60 }); S.simPkey = S.prBase; }
  if (['af', 'afl'].includes(S.scen.rhythm)) { // no organised P wave in the model ECG
    for (const k of LEADS) { const L = S.sim.ecg.leads[k]; for (let b = 0; b < S.sim.vmin - 5; b++) L[b] = 0.03 * Math.sin(b * 0.045 + k.length) * Math.sin(b * 0.017); }
  }
  S.flMap = null; S.afMap = null;
  if (!opt.keepTimeline || !S.timeline) buildTimeline();
  else if (!S.rec) buildTimeline();
  S.simMs = performance.now() - t0;
  drawStrip(); drawCompare(); labUpdate(); updateLegend(); if (S.cv.open) cvBuild(); syncBpm();
}


function buildTimeline() {
  // ventricular beat onsets (time at which ventricular activation starts) and, where the atria run on their own
  // schedule, atrial activation times (SA firing) or a flutter circuit
  const sc = S.scenTL || S.scen, dur = S.rec ? S.rec.duration : 10;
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
  if (S.mode === 'act') { const c = ramp(RAMP_ACT, (offI % cl) / cl); const lit = ph < 18 ? 1.25 : 1; out[o] = Math.min(1, c[0] * lit); out[o+1] = Math.min(1, c[1] * lit); out[o+2] = Math.min(1, c[2] * lit); return; }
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
    const c = ramp(RAMP_ACT, Math.min(1, ph / 220)); out[o] = c[0]; out[o+1] = c[1]; out[o+2] = c[2]; return; }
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
// printouts whose columns are separate snippets: each column's median beat is aligned to the others only to within
// ~10-15 ms, so each column (three simultaneous leads) may slide up to ±16 ms against the model
const COLS = [['I', 'II', 'III'], ['aVR', 'aVL', 'aVF'], ['V1', 'V2', 'V3'], ['V4', 'V5', 'V6']];
const COL_OF = Object.fromEntries(COLS.flatMap((c, k) => c.map(l => [l, k])));
const colSep = () => !!(S.meas && S.meas.columnsSeparate);
const COL_SH = [-16, -12, -8, -4, 0, 4, 8, 12, 16];
function fitScore(leads, vmin, M) {
  let best = { s: -9, lag: 0, per: null };
  const shifts = colSep() ? COL_SH : [0];
  for (const lag of FIT_LAGS) { let s = 0, n = 0; const per = {}, csh = [0, 0, 0, 0];
    for (const [ci, col] of COLS.entries()) { let bs = -9, bsh = 0, bper = null;
      for (const sh of shifts) { let cs = 0; const pp = {};
        for (const l of col) { if (!M[l]) continue; const a = M[l], L = leads[l], b = new Float64Array(a.length), o = Math.round(vmin) - 10 + lag + sh;
          for (let k = 0; k < a.length; k++) b[k] = L[o + k] ?? 0; pp[l] = corr(a, b); cs += pp[l]; }
        if (cs > bs) { bs = cs; bsh = sh; bper = pp; } }
      if (bper) { Object.assign(per, bper); for (const l in bper) { s += bper[l]; n++; } csh[ci] = bsh; } }
    if (n && s / n > best.s) best = { s: s / n, lag, per, csh }; }
  return best;
}
const yieldUI = () => new Promise(r => setTimeout(r, 0));
async function fitModel(sc) {
  const H = S.H, M = fitWindow(); if (!Object.keys(M).length) return null;
  HE.setOrientation(H, null);
  const base = Object.assign({}, sc); let best = null, n = 0;
  const tryAct = async (s, extra) => { const sim = HE.simulate(H, toEngine(s)); const f = fitScore(sim.ecg.leads, sim.vmin, M), v = f.s + ((extra && extra.bonus) || 0);
    if (!best || v > best.v) best = Object.assign({ sc: s, sim, v }, f, extra || {}); if (++n % 4 === 0) await yieldUI(); return f; };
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
    // each plausible block pattern, its ventricular conduction scaled until the model's QRS is as wide as yours; the
    // pattern whose 12-lead shape matches best wins (the reader's own call gets a small head start)
    const qrs = S.meas.qrs || 100, wide = qrs >= 115, key = b => JSON.stringify(Object.keys(b || {}).filter(k => b[k]).sort());
    // a bundle branch block called on criteria stays; other patterns are tried only for a wide QRS without one
    const own = Object.assign({}, sc.blocks || {}), bbb = own.LBB || own.RBB;
    const cands = [own].concat(wide && !bbb ? [{ LBB: 1 }, { RBB: 1 }, { RBB: 1, LAF: 1 }, { RBB: 1, LPF: 1 }, {}, { LAF: 1 }] : []);
    const seen = new Set();
    for (const B of cands) { const k = key(B); if (seen.has(k)) continue; seen.add(k);
      setStatus(`Fitting the model to your ECG: conduction pattern ${seen.size}…`);
      const s = Object.assign({}, sc, { blocks: B, myoCV: undefined }); s.vScale = matchWidth(s, qrs);
      const f = await tryAct(s, { bonus: k === key(own) ? 0.02 : 0 }); if (first == null) first = f.s; }
  }
  // orientation: coarse grid then a finer one around the best; angles beyond ±30° are not allowed and every degree
  // costs a little, so a rotation is kept only when it buys a real improvement
  const pen = o => 0.0008 * (Math.abs(o.x) + Math.abs(o.y) + Math.abs(o.z));
  let bo = { x: 0, y: 0, z: 0 }, bs = best.s, bv = best.s, bl = best.lag, bc = best.csh, k = 0;
  const tryO = async o => { if ([o.x, o.y, o.z].some(v => Math.abs(v) > 30)) return; HE.setOrientation(H, o);
    const e = HE.reforward(H, best.sim, toEngine(best.sc)), f = fitScore(e.leads, best.sim.vmin, M), v = f.s - pen(o);
    if (v > bv) { bv = v; bs = f.s; bo = o; bl = f.lag; bc = f.csh; } if (++k % 6 === 0) { setStatus(`Fitting the model to your ECG: heart orientation (${k})`); await yieldUI(); } };
  for (const z of [-30, -15, 0, 15, 30]) for (const x of [-30, 0, 30]) for (const y of [-30, 0, 30]) await tryO({ x, y, z });
  const c0 = Object.assign({}, bo);
  for (const dz of [-8, 0, 8]) for (const dx of [-15, 0, 15]) for (const dy of [-15, 0, 15]) await tryO({ x: c0.x + dx, y: c0.y + dy, z: c0.z + dz });
  HE.setOrientation(H, null);
  return { sc: best.sc, site: best.site, inRegion: best.inRegion, orient: bo, lag: bl, csh: bc, s0: first, s1: best.s, s2: bs };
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
// ventricular activation span of a scenario (activation solve only), and the conduction scale that makes it equal
// the recorded QRS width (bisection: wider QRS = slower conduction)
function actSpan(s) {
  const H = S.H, e = toEngine(s), p = HE.baseParams(H, e); if (['focal', 'vt', 'chb'].includes(e.rhythm)) p.cv[H.CL.AVN] = 0;
  p.sources = intrinsicSources(e) || HE.sinusSources(H); const at = HE.solve(H, p); let a = Infinity, b = -Infinity;
  for (let i = 0; i < H.N; i++) if (H.A.typ[i] <= 3 && isFinite(at[i])) { if (at[i] < a) a = at[i]; if (at[i] > b) b = at[i]; }
  return b - a;
}
function matchWidth(s, qrs) {
  let lo = 0.3, hi = 2.6;
  for (let it = 0; it < 11; it++) { const m = Math.sqrt(lo * hi), w = actSpan(Object.assign({}, s, { vScale: m })); if (w > qrs) lo = m; else hi = m; }
  return +Math.sqrt(lo * hi).toFixed(3);
}

// ---------------------------------------------------------------- fine fit: regional activation and recovery
// After the global fit, activation time and action-potential duration are adjusted region by region (17 AHA LV
// segments + 4 RV regions, blended smoothly across their borders) so the forward 12-lead follows the recorded
// median beat: first the QRS (activation offsets, -25..+60 ms), then the ST-T (recovery offsets, -120..+120 ms).
// Coordinate search on the mean lead correlation; the activation onset is never moved earlier than the model's own.
const FSEG = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23];
function segWeights() {
  if (S.segW) return S.segW;
  // each segment split into its outer (epicardial) and inner (endocardial) half of the wall
  const H = S.H, A = H.A, N = H.N, W = [];
  for (const sg of FSEG) for (const epi of [true, false]) { const w = new Float32Array(N); let c = 0;
    for (let i = 0; i < N; i++) if (A.typ[i] <= 3 && A.seg[i] === sg && (A.trans[i] < 50) === epi) { w[i] = 1; c++; } if (c > 20) W.push(w); }
  for (let it = 0; it < 5; it++) for (const w of W) { const o = new Float32Array(N); for (let i = 0; i < N; i++) { if (A.typ[i] > 3) continue; let sm = w[i], c = 1; for (const j of H.nbr[i]) if (A.typ[j] <= 3) { sm += w[j]; c++; } o[i] = sm / c; } w.set(o); }
  const tot = new Float32Array(N); for (const w of W) for (let i = 0; i < N; i++) tot[i] += w[i];
  for (const w of W) for (let i = 0; i < N; i++) if (tot[i] > 0) w[i] /= tot[i];
  // sparse: per segment, the nodes it touches
  return (S.segW = W.map(w => { const idx = [], val = []; for (let i = 0; i < N; i++) if (w[i] > 1e-3) { idx.push(i); val.push(w[i]); } return { idx: Int32Array.from(idx), val: Float32Array.from(val) }; }));
}
const sigd2 = x => { const e = Math.exp(-x); return e / ((1 + e) * (1 + e)); };
// forward 12-lead of one field (activation: depolarisation sources; recovery: repolarisation sources) over bins b0..b0+nb
function fieldLeads(T, repol, b0, nb) {
  const H = S.H, N = H.N, A = H.A, LF = H.LF, g = HE.gradients(H, T), tau = repol ? 28 : 2.5, sign = repol ? -1 : 1, pad = Math.ceil(6 * tau);
  const L = nb + 2 * pad, h = Array.from({ length: 9 }, () => new Float64Array(L));
  for (let i = 0; i < N; i++) { if (A.typ[i] > 3 || !isFinite(T[i])) continue; const b = Math.round(T[i]) - b0 + pad; if (b < 0 || b >= L) continue;
    for (let e = 0; e < 9; e++) { const o = (e * N + i) * 3; h[e][b] += LF[o] * g[3*i] + LF[o+1] * g[3*i+1] + LF[o+2] * g[3*i+2]; } }
  const ker = []; for (let k = -pad; k <= pad; k++) ker.push(sigd2(k / tau) / tau);
  const phi = h.map(x => { const o = new Float64Array(nb); for (let b = 0; b < L; b++) { const v = x[b]; if (!v) continue; for (let k = -pad; k <= pad; k++) { const q = b + k - pad; if (q >= 0 && q < nb) o[q] += sign * v * ker[k + pad]; } } return o; });
  const [X, Y, , V1, V2, V3, V4, V5, V6] = phi, c = 0.5, sn = Math.sqrt(3) / 2, gn = H.gain || 1, out = {};
  const mk = f => { const o = new Float64Array(nb); for (let b = 0; b < nb; b++) o[b] = f(b) * gn; return o; };
  out.I = mk(b => X[b]); out.II = mk(b => c * X[b] - sn * Y[b]); out.III = mk(b => -c * X[b] - sn * Y[b]);
  out.aVR = mk(b => -(out.I[b] + out.II[b]) / 2 / gn); out.aVL = mk(b => (out.I[b] - out.III[b]) / 2 / gn); out.aVF = mk(b => (out.II[b] + out.III[b]) / 2 / gn);
  [V1, V2, V3, V4, V5, V6].forEach((v, k) => { out['V' + (k + 1)] = mk(b => v[b]); });
  return out;
}
// limits on the regional fit, in ms. Validation (Dec 2026): wider limits let the fit match the EKG by distorting the map;
// ±10 ms activation and ±12 ms recovery keep the QRS match near 0.98 and the ST-T match near 0.95 while the maps stay close
// to the whole-heart fit. window.__FITCFG overrides (tests only)
const FIT_LIM = () => Object.assign({ aLo: -10, aHi: 10, rLo: -12, rHi: 12, lamA: 0, lamR: 0 }, window.__FITCFG || {});
const rmsOf = d => { let s = 0; for (const v of d) s += v * v; return Math.sqrt(s / (d.length || 1)); };
async function fitDetail(fit, onProgress) {
  const H = S.H, A = H.A, N = H.N, m = S.meas, FL = FIT_LIM(); if (!m || !m.ok) return null;
  HE.setOrientation(H, S.orient || null);
  const sim = HE.simulate(H, toEngine(fit.sc)), lag = fit.lag || 0, v0 = Math.round(sim.vmin), SW = segWeights();
  // recorded windows (1 ms steps from 10 ms before QRS onset): QRS, and onset .. T end + 60 ms for the ST-T
  const sample = (l, k) => { const md = m.med[l]; if (!md) return 0; const x = m.on + k * m.fs / 1000, i = Math.floor(x), f = x - i; return (md.sig[i] ?? 0) * (1 - f) + (md.sig[i + 1] ?? md.sig[i] ?? 0) * f; };
  const leads = LEADS.filter(l => m.med[l]), Wq = Math.round(Math.max(90, Math.min(220, m.qrs || 110))) + 20;
  const qt = m.qt && m.qt > m.qrs + 80 ? m.qt : 400 * Math.sqrt((m.rrMed || 800) / 1000), Wt = Math.min(Math.round(qt + 60), Math.round((m.post / m.fs) * 1000) - 5), tS = Math.round((m.qrs || 100) + 20);
  const MQ = Object.fromEntries(leads.map(l => [l, Float64Array.from({ length: Wq + 10 }, (_, k) => sample(l, k - 10))]));
  const MT = Object.fromEntries(leads.map(l => [l, Float64Array.from({ length: Math.max(0, Wt - tS) }, (_, k) => sample(l, k + tS))]));
  // shape of every lead (correlation) and their sizes relative to each other (one common gain for all 12 leads)
  const score = (Lm, Mm) => { let s = 0, ab = 0, bb = 0, aa = 0; for (const l of leads) { const a = Mm[l], b = Lm[l]; s += corr(b, a); for (let k = 0; k < a.length; k++) { ab += a[k] * b[k]; bb += b[k] * b[k]; aa += a[k] * a[k]; } }
    const g = bb ? ab / bb : 0, nr = aa ? Math.max(0, (aa - 2 * g * ab + g * g * bb) / aa) : 1; return s / leads.length + 0.5 * (1 - Math.min(1, nr)) - 0.5; };
  const at0 = sim.at.slice(0, N), apd0 = new Float32Array(N); for (let i = 0; i < N; i++) apd0[i] = sim.rt[i] - sim.at[i];
  const dA = new Float64Array(SW.length), dR = new Float64Array(SW.length), fA = new Float32Array(N), fR = new Float32Array(N);
  const field = (d, out) => { out.fill(0); SW.forEach((_, k) => { if (!d[k]) return; const { idx, val } = SW[k]; for (let q = 0; q < idx.length; q++) out[idx[q]] += d[k] * val[q]; }); };
  const atOf = () => { field(dA, fA); const T = new Float32Array(N); for (let i = 0; i < N; i++) T[i] = A.typ[i] <= 3 ? Math.max(sim.vmin, at0[i] + fA[i]) : Infinity; return T; };
  // QRS shape, with the model's activation span held to the recorded QRS width (±8 ms free, then penalised)
  const qw = m.qrs || 100, PD = colSep() ? 16 : 0;
  // model leads over a window PD ms wider each side; with separate-snippet columns each column takes its best shift
  const shiftL = (Lm, nb, Mm) => { if (!PD) return Lm; const out = {};
    for (const col of COLS) { let bs = -9, bsh = 0; for (const sh of COL_SH) { let cs = 0; for (const l of col) if (Mm[l] && Lm[l]) cs += corr(Lm[l].subarray(PD + sh, PD + sh + nb), Mm[l]); if (cs > bs) { bs = cs; bsh = sh; } }
      for (const l of col) if (Lm[l]) out[l] = Lm[l].subarray(PD + bsh, PD + bsh + nb); }
    return out; };
  const evalQ = () => { const T = atOf(); let a = Infinity, b = -Infinity; for (let i = 0; i < N; i++) if (A.typ[i] <= 3) { if (T[i] < a) a = T[i]; if (T[i] > b) b = T[i]; }
    return score(shiftL(fieldLeads(T, false, v0 - 10 + lag - PD, Wq + 10 + 2 * PD), Wq + 10, MQ), MQ) - 0.006 * Math.max(0, Math.abs(b - a - qw) - 8) - FL.lamA * rmsOf(dA); };
  let n = 0, lastShow = performance.now();
  // the fit so far, as a detail set the display can use; offered to onProgress whenever it has improved and ~1 s has passed
  const snap = () => { const a = new Float32Array(N), r = new Float32Array(N); field(dA, a); field(dR, r); return { key: detailKey(fit.sc), dA: a, dR: r, vmin: sim.vmin, partial: true }; };
  let dirty = false;
  const offer = async force => { if (!onProgress || !dirty || (!force && performance.now() - lastShow < 1000)) return; dirty = false; await onProgress(snap()); lastShow = performance.now(); };
  const search = async (d, f, steps, lo, hi, label) => {
    let cur = f();
    // up to two sweeps over every region per step size, keeping each move that helps
    for (const st of steps) for (let pass = 0; pass < 2; pass++) { let moved = false;
      for (let k = 0; k < d.length; k++) for (const sg of [1, -1]) { const old = d[k], nv = Math.max(lo, Math.min(hi, old + sg * st)); if (nv === old) continue;
        d[k] = nv; const v = f(); if (v > cur + 1e-4) { cur = v; moved = true; dirty = true; await offer(); break; } d[k] = old;
        if (++n % 8 === 0) { setStatus(`Refining the fit to your EKG: ${label}…`); await yieldUI(); } }
      if (!moved) break; }
    await offer(true);
    return cur;
  };
  const pure = (Lm, Mm) => { let s = 0; for (const l of leads) s += corr(Lm[l], Mm[l]); return s / leads.length; };
  const pureQ = () => pure(shiftL(fieldLeads(atOf(), false, v0 - 10 + lag - PD, Wq + 10 + 2 * PD), Wq + 10, MQ), MQ);
  const q0 = pureQ(); await search(dA, evalQ, [8, 4], FL.aLo, FL.aHi, 'regional activation'); const q1 = pureQ();
  let t0 = null, t1 = null;
  if (MT[leads[0]].length > 40) {
    const atF = atOf();
    const evalT = () => { field(dR, fR); const R = new Float32Array(N); for (let i = 0; i < N; i++) R[i] = A.typ[i] <= 3 ? atF[i] + apd0[i] + fR[i] : Infinity; return score(shiftL(fieldLeads(R, true, v0 + lag + tS - PD, Wt - tS + 2 * PD), Wt - tS, MT), MT) - FL.lamR * rmsOf(dR); };
    const pureT = () => { field(dR, fR); const R = new Float32Array(N); for (let i = 0; i < N; i++) R[i] = A.typ[i] <= 3 ? atF[i] + apd0[i] + fR[i] : Infinity; return pure(shiftL(fieldLeads(R, true, v0 + lag + tS - PD, Wt - tS + 2 * PD), Wt - tS, MT), MT); };
    t0 = pureT(); await search(dR, evalT, [12, 12, 6], FL.rLo, FL.rHi, 'regional recovery'); t1 = pureT();
  }
  field(dA, fA); field(dR, fR);
  return { key: detailKey(fit.sc), dA: Float32Array.from(fA), dR: Float32Array.from(fR), vmin: sim.vmin, q0, q1, t0, t1 };
}
function detailKey(sc) { return JSON.stringify([sc.rhythm, sc.blocks, sc.vScale, sc.focus, sc.myoCV, sc.septSlow, sc.lvSlow]); }
// the regional offsets on a fresh simulation of the fitted scenario; actToo=false keeps the simulated activation
// (paced beats) and adds only the recovery offsets
function applyDetail(sim, actToo) {
  const D = S.detail, H = S.H, A = H.A, N = H.N, at = sim.at.slice(), rt = sim.rt.slice();
  for (let i = 0; i < N; i++) { if (A.typ[i] > 3 || !isFinite(at[i])) continue; const apd = sim.rt[i] - sim.at[i];
    if (actToo) at[i] = Math.max(D.vmin, at[i] + D.dA[i]); rt[i] = at[i] + apd + D.dR[i]; }
  let vmin = Infinity, vmax = -Infinity, rmax = -Infinity; for (let i = 0; i < N; i++) if (A.typ[i] <= 3 && isFinite(at[i])) { vmin = Math.min(vmin, at[i]); vmax = Math.max(vmax, at[i]); rmax = Math.max(rmax, rt[i]); }
  const T = Math.ceil(rmax + 120);
  return Object.assign(sim, { at, rt, vmin, vmax, rmax, T, ecg: HE.forwardECG(H, at, rt, { T, dt: 1, gain: H.gain || 1 }) });
}
// per-lead amplitude (electrode distance and chest conduction vary between people): least-squares gain of each modeled
// lead against the recorded median beat, kept within 0.6-1.6x of their common gain
function fitLeadGains() {
  const m = S.meas, sim = S.sim; S.leadGain = null; if (!m || !m.ok || !sim) return;
  const G2 = {}, lag = S.fitLag || 0, n = Math.round(((m.qt || 400) + 80));
  for (const l of LEADS) { const md = m.med[l], L = sim.ecg.leads[l]; if (!md || !L) continue; let num = 0, den = 0;
    for (let k = -20; k < n; k += 2) { const i = Math.round(m.on + k * m.fs / 1000); if (i < 0 || i >= md.sig.length) continue; const a = L[Math.round(sim.vmin) + k + lag + ((S.colShift && S.colShift[COL_OF[l]]) || 0)] || 0; num += a * md.sig[i]; den += a * a; }
    G2[l] = den ? num / den : 1; }
  // a common gain, then each lead within 0.6-1.6x of it
  const vals = Object.values(G2).filter(v => v > 0).sort((a, b) => a - b), cg = vals.length ? vals[vals.length >> 1] : 1;
  for (const l in G2) G2[l] = cg * Math.max(0.6, Math.min(1.6, (G2[l] > 0 ? G2[l] : cg) / cg));
  S.leadGain = G2;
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
  setStatus('Loading ' + label + ' …'); setPick(label);
  const r = await fetch('../samples/' + name + '.png'); const blob = await r.blob();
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
  const base = new URL('../vendor/pdfjs/', document.baseURI).href;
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
  if (!tnPromise) tnPromise = TraceNet.load(new URL('../model/', document.baseURI).href).then(() => true).catch(e => { console.warn('TraceNet unavailable', e); return false; });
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
  // results are shown as soon as each stage has one, and replaced as better ones arrive; a newer upload stops this one
  const tok = (S.anaTok = (S.anaTok || 0) + 1), live = () => S.anaTok === tok && S.img === c;
  try { D = DG.digitize(im, o); } catch (err) { setStatus('Digitisation failed: ' + err.message, true); return; }
  m = DG.measure(D);
  let shown = false;
  if (m.ok) { const sc0 = adoptReading(D, m).scenario; showFit(sc0, true); shown = true; setStatus('First look shown — fitting the model to your EKG…'); await yieldUI(); if (!live()) return; }
  // second reading with the learned trace finder (TraceNet); it wins when the two readings disagree on the beat count
  // (for speed it runs only when the first reading looks doubtful: no usable traces, few beats, or beats that disagree)
  const doubt = !m.ok || m.nBeats < 4 || (m.quality != null && m.quality < 0.7);
  const net = S.sampleName || !doubt ? false : await traceNetReady();   // bundled samples are clean
  if (net) {
    setStatus('Checking the trace with the neural trace finder…'); await new Promise(r => setTimeout(r, 30));
    try {
      const D2 = DG.digitize(im, Object.assign({}, o, { traceMask: netMaskCached }));
      if (D2.traceSource === 'net') { const m2 = DG.measure(D2);
        if (m2.ok && (!m.ok || Math.abs(m2.nBeats - m.nBeats) > 1)) { D = D2; m = m2; shown = false; } }
    } catch (e) { console.warn('TraceNet reading failed', e); }
    if (!live()) return;
  }
  if (!m.ok) { S.dig = D; S.pList = null; $('#sel-layout').dataset.auto = D.layout; setStatus('Could not find usable lead traces — adjust layout / rows (drag the blue row lines) and re-analyse.', true); drawOverlay(); return; }
  const out = shown ? S.interp : adoptReading(D, m), sc = out.scenario;
  if (!shown) { showFit(sc, true); setStatus('First look shown — fitting the model to your EKG…'); await yieldUI(); if (!live()) return; }
  const fit = await fitModel(sc);
  if (!live()) return;
  if (fit) {
    const A = S.H.A;
    S.orient = fit.orient; S.fitLag = fit.lag; S.fitCV = fit.sc.myoCV; S.colShift = colSep() ? fit.csh : null;
    if (sc.rhythm === 'vt') {
      out.findings.push({ k: 'Model exit-site match', v: `${IP.SEGNAME[A.seg[fit.site]]}${fit.inRegion ? '' : ' (outside the ECG-derived region)'}`, d: fit.inRegion ? 'best of the candidate exit sites inside the ECG-derived region; runners-up: ' + S.vtCands.slice(1).map(c => IP.SEGNAME[A.seg[c.i]]).join(', ') : 'a whole-heart search matched the QRS clearly better than any site inside the ECG-derived region', ref: 'template matching of QRS morphology, after Sapp et al. 2017' });
      setMarkers(fit.inRegion ? S.vtCands.map(c => c.i) : [fit.site], [PAL.teal, [0.9, 0.9, 0.9], [0.6, 0.6, 0.6]]);
    } else setMarkers([]);
    if (S.atrialFit && fit.sc.rhythm === 'atrial') { const A2 = S.H.A, fa = S.atrialFit, ra = A2.typ[fa.i] === 4 ? 'right' : 'left', y = S.H.pos[3 * fa.i + 1], ys = S.H.pos[3 * A2.sa + 1];
      out.findings.push({ k: 'Model atrial focus', v: `${ra} atrium, ${y < ys - 25 ? 'low' : y < ys - 10 ? 'mid' : 'high'}`, d: `atrial site whose simulated P wave best matches yours (P correlation ${fa.score.toFixed(2)}; sinus node ${fa.saScore.toFixed(2)})` }); }
    out.findings.push({ k: 'Model fit to your ECG', v: `QRS correlation ${fit.s0.toFixed(2)} → ${fit.s2.toFixed(2)}`, d: `mean over the leads, after fitting ${sc.rhythm === 'vt' ? 'the exit site' : 'ventricular conduction velocity' + (fit.sc.myoCV ? ` (${fit.sc.myoCV} m/s)` : '')} and the heart's orientation in the chest (${orientText(fit.orient)}; the 3D view keeps the standard orientation); recorded beat shifted ${fit.lag} ms against the model` });
    S.detail = null; S.leadGain = null;
    showFit(fit.sc); setStatus('Model fitted — refining region by region…');   // the conduction-pattern fit, while the regions are tuned
    { const D = await fitDetail(fit, async P => { if (!live()) return; S.detail = P; showFit(fit.sc); await yieldUI(); });
      if (!live()) return;
      if (D) { S.detail = D;
        out.findings.push({ k: 'Regional fit', v: `QRS ${D.q0.toFixed(2)} → ${D.q1.toFixed(2)}` + (D.t1 != null ? ` · ST-T ${D.t0.toFixed(2)} → ${D.t1.toFixed(2)}` : ''), d: 'activation and recovery times adjusted by region (17 LV segments, 4 RV regions), within ±10–12 ms, to follow your median beat' }); } }
    showFit(fit.sc);
  } else { setMarkers([]); showFit(sc); }
  setStatus((sc.lowQuality ? 'Low tracing quality — enlarge the EKG card to check the tracing. ' : '') + `${D.layout}, ${m.nBeats} beats, fitted`);
  updatePSum();
}
// take a reading (digitised traces + measurements) as the current EKG: interpretation, recording length, fresh fit state
function adoptReading(D, m) {
  S.dig = D; S.pList = null; $('#sel-layout').dataset.auto = D.layout;
  S.meas = m; S.rec = { duration: Math.max(2.5, Math.min(30, D.debug.totalSec || 10)), D };
  const out = IP.interpret(m); S.interp = out; S.vtCands = [];
  S.orient = null; S.fitLag = 0; S.fitCV = undefined; S.atrialFit = null; S.detail = null; S.leadGain = null; S.colShift = null;
  return out;
}
// show a scenario on the current EKG without disturbing playback; first: also lay out the recording's timeline and
// start playback at its first beat
function showFit(sc, first) {
  if (sc.rhythm === 'vt' && !sc.focus && sc.vt) sc = Object.assign({}, sc, { focus: [firstInSegments(sc.vt.segments)] });
  const t = S.t; runScenario(sc, { keepTimeline: true }); fitLeadGains(); buildTimeline(); drawCompare(); if (S.cv.open) cvBuild();
  if (first) { S.t = S.timeline.onsets[0] ? Math.max(0, S.timeline.onsets[0] - 0.25) : 0; if (!S.sampleName) $('#sel-demo').value = '';
    drawOverlay(); setPick(S.sampleName || 'Uploaded EKG');   // no diagnosis shown for an upload
    if (!$('#ekg-card').classList.contains('big')) $('#src').hidden = true; }
  else S.t = t;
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
  const cnv = $('#strip'); if (!cnv) return; const W = cnv.clientWidth, H = cnv.clientHeight; const dpr = Math.min(2, devicePixelRatio || 1);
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
  x.strokeStyle = (LT ? 'rgba(106,18,80,.07)' : 'rgba(255,235,248,.06)'); for (let s = 0; s < dur; s += 0.2) { const px = s / dur * W; x.beginPath(); x.moveTo(px, 0); x.lineTo(px, H); x.stroke(); }
  const mid = H * 0.58, sc = H * 0.3;
  if (meas) { x.strokeStyle = (LT ? 'rgba(150,56,120,.5)' : 'rgba(211,194,206,.55)'); x.lineWidth = 1; x.beginPath(); for (let i = 0; i < meas.sig.length; i += 2) { const px = (meas.t0 + i / meas.fs) / dur * W, py = mid - meas.sig[i] * sc; i ? x.lineTo(px, py) : x.moveTo(px, py); } x.stroke(); }
  x.strokeStyle = (LT ? '#d81b84' : '#f991cc'); x.lineWidth = 1.4; x.beginPath(); for (let i = 0; i < n; i++) { const px = i / n * W, py = mid - y[i] * sc; i ? x.lineTo(px, py) : x.moveTo(px, py); } x.stroke();
  x.fillStyle = (LT ? '#963878' : '#d9a9cf'); x.font = '11px system-ui'; x.fillText('II', 6, 12);
}
function drawCompare() {
  const HI = cvHiLeads();
  const cnv = $('#cmp'); const W = cnv.clientWidth, Hh = cnv.clientHeight; const dpr = Math.min(2, devicePixelRatio || 1);
  cnv.width = W * dpr; cnv.height = Hh * dpr; const x = cnv.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0);
  x.clearRect(0, 0, W, Hh);
  if (!S.sim) return;
  // layout: 4x3 on wide screens; on a phone one lead at a time (chips choose it) or, with the 12 button, all twelve in
  // 4x3 in the same space; 6x2 when the card is enlarged
  const mob = PHONE.matches, big = $('#ekg-card').classList.contains('big'), g43 = [['I', 'aVR', 'V1', 'V4'], ['II', 'aVL', 'V2', 'V5'], ['III', 'aVF', 'V3', 'V6']];
  const order = big ? (mob ? [['I', 'V1'], ['II', 'V2'], ['III', 'V3'], ['aVR', 'V4'], ['aVL', 'V5'], ['aVF', 'V6']] : g43) : S.grid12 ? g43 : [[S.oneLead || 'II']];
  const rows = order.length, cols = order[0].length, cw = W / cols, ch = Hh / rows, shownL = order.flat();
  const sim = S.sim, ref = S.refSim, t0 = Math.round(ref ? Math.min(sim.vmin, ref.vmin) : sim.vmin) - 220, t1 = t0 + 760, span = t1 - t0;
  const m = S.meas && S.meas.ok ? S.meas : null;
  setCardLegend(m, ref);
  // amplitude fit of model to measured (single gain)
  let g = 1;
  if (m) { let num = 0, den = 0; for (const l of LEADS) { const md = m.med[l]; if (!md) continue; for (let k = 0; k < 140; k += 2) { const a = sim.ecg.leads[l][Math.round(sim.vmin) + k + (S.fitLag || 0)] || 0, b = md.sig[m.on + Math.round(k * m.fs / 1000)] || 0; num += a * b; den += a * a; } } if (den) g = Math.max(0.2, Math.min(5, Math.abs(num / den))); }
  S.cmpGain = g;
  let mx = 0.6; for (const l of shownL) { const L = sim.ecg.leads[l]; for (let b = Math.max(0, t0); b < Math.min(L.length, t1); b += 3) { const v = L[b] * (S.leadGain && S.leadGain[l] || g); if (sim.pace && sim.spikeAt && sim.spikeAt.some(q => Math.abs(q - b) < 4)) continue; mx = Math.max(mx, Math.abs(v)); } if (ref) { const R = ref.ecg.leads[l]; for (let b = Math.max(0, t0); b < Math.min(R.length, t1); b += 3) mx = Math.max(mx, Math.abs(R[b] * g)); } }
  const ys = ch * 0.42 / mx;
  for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
    const l = order[r][c]; const ox = c * cw, oy = r * ch + ch / 2;
    { const h = HI[l]; if (h) { x.fillStyle = h === 'b' ? CV_COL.bCss : CV_COL.aCss; x.fillRect(ox + 1, r * ch + 1, cw - 2, ch - 2); } }
    x.strokeStyle = (LT ? 'rgba(106,18,80,.08)' : 'rgba(249,145,204,.09)'); x.strokeRect(ox + 0.5, r * ch + 0.5, cw - 1, ch - 1);
    x.fillStyle = (LT ? '#963878' : '#d9a9cf'); x.font = (rows === 1 ? '12px' : '10px') + ' system-ui'; x.fillText(l, ox + 5, r * ch + (rows === 1 ? 15 : 11));
    if (false) { const md = m.med[l].sig; x.strokeStyle = 'rgba(200,196,180,.65)'; x.lineWidth = 1.2; x.beginPath(); let first = true; for (let i = 0; i < md.length; i++) { const tt = (i - m.on) / m.fs * 1000 + sim.vmin + (S.fitLag || 0); if (tt < t0 || tt > t1) continue; const px = ox + (tt - t0) / span * cw, py = oy - md[i] * ys; first ? x.moveTo(px, py) : x.lineTo(px, py); first = false; } x.stroke(); }
    const gl = S.leadGain && S.leadGain[l] ? S.leadGain[l] : g;
    if (ref) { const R = ref.ecg.leads[l]; x.strokeStyle = (LT ? 'rgba(216,27,132,.65)' : 'rgba(224,48,143,.75)'); x.lineWidth = 1.1; x.beginPath(); for (let b = Math.max(0, t0); b < Math.min(R.length, t1); b += 2) { const px = ox + (b - t0) / span * cw, py = oy - R[b] * gl * ys; b === Math.max(0, t0) ? x.moveTo(px, py) : x.lineTo(px, py); } x.stroke(); }
    const L = sim.ecg.leads[l]; x.strokeStyle = (LT ? '#6a1250' : '#f991cc'); x.lineWidth = 1.3; x.beginPath(); for (let b = Math.max(0, t0); b < Math.min(L.length, t1); b += 2) { const px = ox + (b - t0) / span * cw, py = oy - L[b] * gl * ys; b === Math.max(0, t0) ? x.moveTo(px, py) : x.lineTo(px, py); } x.stroke();
  }
  // QTc scale under the bottom row: from QRS onset, where the T wave would end for each QTc at the current rate, so it
  // slides with the beat as the rate changes. Fridericia (QT = QTc·∛RR). Faint dots every 10 ms of QTc, ticks at 400/450/500.
  { const O = S.timeline && S.timeline.onsets, rr = O && O.length > 2 ? (O[O.length - 1] - O[0]) / (O.length - 1) * 1000 : 60000 / Math.max(20, scenRate(S.scen || {}));
    const k = Math.cbrt(rr / 1000), col = LT ? '106,18,80' : '217,169,207', r = rows - 1, yb = r * ch + ch - (rows === 1 ? 10 : 6);
    x.font = (rows === 1 ? '9px' : '8px') + ' system-ui'; x.textAlign = 'center';
    for (let c = 0; c < cols; c++) { const ox = c * cw, X = t => ox + (t - t0) / span * cw, x0 = X(sim.vmin);
      x.strokeStyle = `rgba(${col},.3)`; x.lineWidth = 1; x.beginPath(); x.moveTo(x0, yb - 4); x.lineTo(x0, yb + 3); x.stroke();
      x.fillStyle = `rgba(${col},.4)`; x.textAlign = 'right'; x.fillText('QTc', x0 - 3, yb + 3); x.textAlign = 'center';
      const lab = rows === 1 || cw > 140, step = (X(sim.vmin + 50 * k) - X(sim.vmin)) < 24 ? 100 : 50;   // label spacing that fits
      for (let q = 340; q <= 560; q += 10) { const xx = X(sim.vmin + q * k); if (xx > ox + cw - 4) break; const big = q % 50 === 0;
        x.fillStyle = `rgba(${col},${big ? .45 : .25})`;
        if (big) { x.fillRect(xx - 0.5, yb - 3, 1, 6); if (lab && q % step === 0) x.fillText(q, xx, yb - 5); } else { x.beginPath(); x.arc(xx, yb, 0.9, 0, 7); x.fill(); } } }
    x.textAlign = 'start'; }
  S.cmpGeom = { t0, span, cw, ch, cols, rows, ys, g, order };
  S.ph = null; // geometry changed: restart the phosphor trail
}
function drawCursors() {
  // rhythm-strip cursor line
  const c1 = $('#strip-cur'); const TL = S.timeline; if (!TL) return;
  { const f = $('#scrub-fill'); if (f) f.style.width = (S.t / TL.dur * 100).toFixed(2) + '%'; }
  if (c1) { const W = c1.clientWidth, H = c1.clientHeight; if (c1.width !== W || c1.height !== H) { c1.width = W; c1.height = H; }
    const x = c1.getContext('2d'); x.clearRect(0, 0, W, H); x.strokeStyle = (LT ? '#6a1250' : '#e2afde'); x.lineWidth = 1.5;
    const px = S.t / TL.dur * W; x.beginPath(); x.moveTo(px, 0); x.lineTo(px, H); x.stroke(); }
  drawPhosphor();
  if (S.cv.open) { cvDraw(); if (S.cv.inHeart) cvHeartFrame(); }
}
// median-beat panel: a phosphor dot rides each model trace and leaves a slowly fading trail (CRT style)
function drawPhosphor() {
  const cnv = $('#cmp-cur'), G2 = S.cmpGeom; if (!cnv || !G2 || !S.sim) return;
  const dpr = Math.min(2, window.devicePixelRatio || 1), W = cnv.clientWidth, H = cnv.clientHeight;
  const PW = Math.round(W * dpr), PH = Math.round(H * dpr); if (!PW || !PH) return;   // 12-lead hidden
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
      pts.push([c * G2.cw + (tv - G2.t0) / G2.span * G2.cw, r * G2.ch + G2.ch / 2 - v * ((S.leadGain && S.leadGain[G2.order[r][c]]) || G2.g) * G2.ys]);
    }
    const prev = S.ph;
    if (prev && tv > prev.tv && tv - prev.tv < 60) {
      tr.lineCap = 'round'; tr.lineJoin = 'round';
      tr.strokeStyle = (LT ? 'rgba(216,27,132,0.15)' : 'rgba(249,145,204,0.12)'); tr.lineWidth = 3; tr.beginPath(); pts.forEach((p, k) => { tr.moveTo(prev.pts[k][0], prev.pts[k][1]); tr.lineTo(p[0], p[1]); }); tr.stroke();
      tr.strokeStyle = (LT ? 'rgba(216,27,132,0.5)' : 'rgba(252,190,225,0.55)'); tr.lineWidth = 1.2; tr.beginPath(); pts.forEach((p, k) => { tr.moveTo(prev.pts[k][0], prev.pts[k][1]); tr.lineTo(p[0], p[1]); }); tr.stroke();
    }
    S.ph = { tv, pts };
  } else S.ph = null;
  // compose: trail, then the bright beam spot on top
  const x = cnv.getContext('2d'); x.setTransform(1, 0, 0, 1, 0, 0); x.clearRect(0, 0, PW, PH); x.drawImage(S.phC, 0, 0);
  if (pts) {
    x.setTransform(dpr, 0, 0, dpr, 0, 0);
    for (const [px, py] of pts) {
      if (!isFinite(px) || !isFinite(py)) continue;
      const gr = x.createRadialGradient(px, py, 0, px, py, 3.2);
      gr.addColorStop(0, (LT ? 'rgba(106,18,80,0.85)' : 'rgba(255,240,248,0.85)')); gr.addColorStop(0.5, (LT ? 'rgba(216,27,132,0.35)' : 'rgba(249,145,204,0.35)')); gr.addColorStop(1, (LT ? 'rgba(216,27,132,0)' : 'rgba(249,145,204,0)'));
      x.fillStyle = gr; x.beginPath(); x.arc(px, py, 3.2, 0, Math.PI * 2); x.fill();
    }
  }
}
function renderBeatTicks() {}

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
let stT = 0;
function setStatus(t, err) { const s = $('#status'); s.textContent = t; s.classList.toggle('err', !!err); s.classList.remove('fade'); clearTimeout(stT);
  if (!err && !/…$/.test(t)) stT = setTimeout(() => s.classList.add('fade'), 4500); }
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
  normal: { label: 'Normal sinus rhythm', sc: { rhythm: 'sinus', hr: 72, pr: 160 }, note: 'SA node → atria (Bachmann’s bundle) → AV node delay → His → bundle branches → Purkinje. Earliest LV activation mid-septum, latest posterobasal LV (Durrer; Kloosterman 2025).' },
  avb1: { label: 'First-degree AV block', sc: { rhythm: 'sinus', hr: 64, pr: 280 }, note: 'Prolonged AV-nodal delay (PR 280 ms); ventricular sequence unchanged.' },
  // LBBB as seen in CRT candidates: transseptal conduction 40-50 ms, longer in heart failure, then ~50 ms to the
  // posterolateral endocardium and ~50 ms more through its wall (van Stipdonk et al. 2015). Here, as in a failing left
  // ventricle: LV free-wall myocardium conducts at 0.6/1.7 = 0.35 m/s (RV and septum spared), giving a QRS of ~166 ms.
  // Paced, the same heart behaves as in CRT patients: RV pacing wider than the LBBB (~180 ms), LV-only (no fusion)
  // widest (~205 ms), BiV narrower than the LBBB (~150 ms)
  lbbb: { label: 'Left bundle branch block', sc: { rhythm: 'sinus', hr: 70, pr: 170, blocks: { LBB: 1 }, lvSlow: 1.7 }, note: 'LV activated across the septum from the right; posterolateral wall last (Ponnusamy et al.; van Stipdonk et al. 2015).' },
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
  vt_inf: { label: 'Scar VT, LV inferobasal exit', sc: { rhythm: 'vt', hr: 150, vtSegs: [4] }, note: 'Superior axis; positive precordial forces with posterobasal exit.' },
  // paced rhythms: a rhythm plus Lead Lab settings (dual-chamber devices: the RA lead senses each P wave, the ventricular
  // leads fire one AV delay later)
  pace_rv: { label: 'Paced, RV apex (complete heart block)', sc: { rhythm: 'chb', hr: 38, atrialRate: 72, escape: 'junctional' }, lab: { ra: true, mode: 'rv', rv: 'apex' },
    note: 'A dual-chamber pacemaker tracks the sinus P waves and paces the RV apex. The LV is reached late, across the septum and from the apex up: a wide LBBB-like QRS with a superior axis (van Stipdonk et al. 2015).' },
  pace_lbbap: { label: 'Paced, left bundle branch area (complete heart block)', sc: { rhythm: 'chb', hr: 38, atrialRate: 72, escape: 'junctional' }, lab: { ra: true, mode: 'rv', rv: 'lbbap' },
    note: 'The lead is screwed through the septum to the left bundle, so the LV is activated through its own conduction system: a narrower paced QRS, with a terminal r′ in V1 because the RV activates last (Huang, Circulation 2025).' },
  pace_crt: { label: 'Biventricular pacing (CRT) in LBBB', sc: { rhythm: 'sinus', hr: 70, pr: 170, blocks: { LBB: 1 }, lvSlow: 1.7 }, lab: { ra: true, mode: 'biv', rv: 'lsep', vein: 'lat', pole: 'P4' },
    note: 'Cardiac resynchronization: RV and LV (lateral coronary vein) leads pace together 120 ms after each sensed P wave, and the wave from the right bundle joins in (fusion). The LV lateral wall is no longer last, and the QRS narrows from about 165 to 130 ms (van Stipdonk et al. 2015; Singh et al. 2005).' },
  pace_lbbap_lbbb: { label: 'Left bundle branch area pacing in LBBB', sc: { rhythm: 'sinus', hr: 70, pr: 170, blocks: { LBB: 1 }, lvSlow: 1.7 }, lab: { ra: true, mode: 'rv', rv: 'lbbap' },
    note: 'Conduction system pacing beyond the block in the left bundle, an alternative to biventricular CRT: the LV activates through its own fascicles and the QRS narrows from about 165 to 115 ms (Huang, Circulation 2025).' }
};
// an example's name follows its rate where the definition depends on it: sinus rhythm under 60/min is sinus
// bradycardia and over 100/min sinus tachycardia (100 itself counts as tachycardia); atrial fibrillation gets a slow or
// rapid ventricular response; an atrial focus at 100/min or less is an ectopic atrial rhythm, and a ventricular one an
// accelerated idioventricular rhythm
const SINUS_DX = ['avb1', 'lbbb', 'rbbb', 'lafb', 'er'];
const AIVR_NAME = { vt_rvot: 'Accelerated idioventricular rhythm, outflow tract (RVOT)', vt_apex: 'Accelerated idioventricular rhythm, LV apical exit', vt_inf: 'Accelerated idioventricular rhythm, LV inferobasal exit' };
function demoLabel(k, hr) {
  const d = DEMOS[k]; if (!d) return null; const L = d.label; if (!isFinite(hr)) return L; hr = Math.round(hr);
  const sinus = hr < 60 ? 'Sinus bradycardia' : hr >= 100 ? 'Sinus tachycardia' : 'Normal sinus rhythm';
  if (k === 'normal') return sinus;
  if (SINUS_DX.includes(k)) return hr < 60 || hr >= 100 ? L + ', ' + sinus.toLowerCase() : L;
  if (k === 'af') return hr < 60 ? L + ', slow ventricular response' : hr > 100 ? L + ', rapid ventricular response' : L;
  if (k === 'eat' && hr <= 100) return 'Ectopic atrial rhythm, low right atrial focus';
  if (AIVR_NAME[k] && hr <= 100) return AIVR_NAME[k];
  return L;
}
function pickRateName() { const k = $('#sel-demo').value; if (!DEMOS[k] || S.rec || !S.scen || S.ectopic) return; setPick(demoLabel(k, scenRate(S.scen))); }
function loadDemo(k) {
  const d = DEMOS[k]; if (!d) return; setPick(demoLabel(k, d.sc.hr));
  // a paced example sets the leads; the next unpaced example stops pacing and puts back the lead settings from before
  const LK = ['vein', 'pole', 'rv', 'mode', 'ra', 'av', 'vv', 'lat'];
  if (d.lab) { if (!S.lab.demo) S.lab.pre = Object.fromEntries(LK.map(k => [k, S.lab[k]]));
    Object.assign(S.lab, { vein: 'lat', pole: 'M2', rv: 'lsep', av: 120, vv: 0, lat: 0 }, d.lab); S.lab.demo = true; S.lab.sugK = 'demo'; S.lab.cur = null; }
  else if (S.lab.demo) { Object.assign(S.lab, S.lab.pre || {}, { mode: 'off' }); S.lab.demo = false; }
  S.rec = null; S.meas = null; S.interp = null; S.img = null; S.dig = null; S.pList = null; S.detail = null; S.leadGain = null; drawOverlay(); updatePSum();
  const sc = JSON.parse(JSON.stringify(d.sc));
  if (sc.vtSegs) { sc.focus = [firstInSegments(sc.vtSegs)]; setMarkers(sc.focus); } else setMarkers([]);
  runScenario(sc); buildTimeline(); S.t = 0; 
}

// ---------------------------------------------------------------- transport
let lastT = 0;
// drawn icons, the same size in every font (the ► character rendered far smaller than ❚❚)
const ICON_PAUSE = '<svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true"><rect x="3.5" y="2.5" width="3" height="11" rx="1" fill="currentColor"/><rect x="9.5" y="2.5" width="3" height="11" rx="1" fill="currentColor"/></svg>', ICON_PLAY = '<svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true"><path d="M4.5 2.6v10.8a.8.8 0 0 0 1.2.7l8.4-5.4a.8.8 0 0 0 0-1.4L5.7 1.9a.8.8 0 0 0-1.2.7z" fill="currentColor"/></svg>';
function syncPlay() { $('#btn-play').innerHTML = S.playing ? ICON_PAUSE : ICON_PLAY; $('#btn-play').setAttribute('aria-label', S.playing ? 'Pause' : 'Play'); }
function frame(now) {
  const dt = Math.min(0.1, (now - lastT) / 1000); lastT = now;
  const TL = S.timeline;
  if (S.playing && TL) { S.t += dt * S.speed; if (S.t > TL.dur) S.t = 0; }
  if (S.sim) updateColors(S.t);
  if (!!S.rec !== G.bpmRec) { G.bpmRec = !!S.rec; syncBpm(); }   // a recording keeps its own rate: no slider
  draw(); drawCursors();
  if (S.img && !$('#src').hidden && (S.playing || S._lastOv !== S.t)) { if (now - (S._ovT || 0) > 60) { drawOverlay(); S._ovT = now; S._lastOv = S.t; } }
  requestAnimationFrame(frame);
}

function bindUI() {
  bindBpm();
  // the logo opens a small menu (site home, About): the footer link is hidden on phones
  { const b = $('#brand-btn'), m = $('#brand-menu'), set = o => { m.hidden = !o; b.setAttribute('aria-expanded', o); };
    b.onclick = e => { e.stopPropagation(); set(m.hidden); };
    document.addEventListener('pointerdown', e => { if (!m.hidden && !m.contains(e.target) && !b.contains(e.target)) set(false); });
    document.addEventListener('keydown', e => { if (e.key === 'Escape' && !m.hidden) { set(false); b.focus(); } }); }
  $('#btn-play').onclick = () => { S.playing = !S.playing; syncPlay(); };
  // playback speed: slow motion (to follow the activation wave) or real time (the heart beats at the set rate)
  const SLOW = 0.1, spd = $('#btn-spd');
  const setSp = v => { S.speed = v; const rt = v === 1; spd.textContent = rt ? '1×' : SLOW + '×'; spd.classList.toggle('on', rt);
    spd.setAttribute('aria-label', rt ? 'Playback speed: real time. Switch to slow motion' : 'Playback speed: slow motion. Switch to real time'); };
  spd.onclick = () => setSp(S.speed === 1 ? SLOW : 1); setSp(SLOW);
  document.addEventListener('keydown', e => { if (/INPUT|SELECT|TEXTAREA/.test(e.target.tagName) && e.target.type !== 'range') return; if (e.target.type === 'range') return;
    if (e.code === 'Escape') closePops();
    if (e.code === 'Space') { e.preventDefault(); S.playing = !S.playing; syncPlay(); }
    if (e.code === 'ArrowRight') { S.t = Math.min(S.timeline.dur, S.t + (e.shiftKey ? 0.05 : 0.005)); S.playing = false; syncPlay(); }
    if (e.code === 'ArrowLeft') { S.t = Math.max(0, S.t - (e.shiftKey ? 0.05 : 0.005)); S.playing = false; syncPlay(); } });
  $('#file').addEventListener('change', e => { const f = e.target.files[0]; closePops(); if (f) { S.rowOverride = null; setPick('Uploaded EKG'); handleFile(f); } e.target.value = ''; });
  const dz = $('#drop'); ['dragover', 'dragenter'].forEach(ev => document.addEventListener(ev, e => { e.preventDefault(); dz.classList.add('on'); }));
  ['dragleave', 'drop'].forEach(ev => document.addEventListener(ev, e => { e.preventDefault(); if (ev === 'drop' || e.target === dz) dz.classList.remove('on'); }));
  document.addEventListener('drop', e => { const f = e.dataTransfer.files[0]; if (f) { S.rowOverride = null; setPick('Uploaded EKG'); handleFile(f); } });
  $('#sel-demo').onchange = e => { const v = e.target.value; if (!v) return; if (v.startsWith('sample:')) { const [, n] = v.split(':'); loadSample(n, e.target.selectedOptions[0].textContent); } else { loadDemo(v); if (window.EKGShare) S.srcT = EKGShare.save({ kind: 'demo', value: v }); } syncPick(); };
  for (const id of ['#sel-layout', '#sel-speed']) $(id).onchange = () => { S.rowOverride = null; analyseImage(); };
  $('#btn-reanalyse').onclick = () => { S.rowOverride = null; analyseImage(); };
  $('#btn-pedit').onclick = () => { S.pEdit = !S.pEdit; $('#btn-pedit').setAttribute('aria-pressed', S.pEdit); $('#ecg-wrap').classList.toggle('pedit', S.pEdit); setStatus(S.pEdit ? 'Tap a ▼ to remove a P wave, or tap the tracing to add one.' : 'P-wave editing off.'); };
  $('#btn-pauto').onclick = () => { S.pList = null; remeasure(); };
  $('#chk-trace').onchange = drawOverlay;
  // picker
  buildPicker();
  $('#pick-btn').onclick = e => { e.stopPropagation(); togglePop('#pick-menu', '#pick-btn'); };
  // maps
  document.querySelectorAll('#maps-seg button').forEach(b => b.onclick = () => setMode(b.dataset.m));
  $('#t-heart').onchange = e => { S.showHeart = e.target.checked; }; $('#t-cs').onchange = e => { S.showCS = e.target.checked; }; $('#t-purk').onchange = e => { S.showPurk = e.target.checked; };
  $('#t-lab').onchange = e => { S.labels = e.target.checked; };
  // every display box starts from the page's own state (browsers can restore a box's old tick on reload)
  $('#t-cs').checked = !!S.showCS; $('#t-purk').checked = !!S.showPurk; $('#t-tor').checked = !!S.showTorso; $('#t-elec').checked = !!S.showElec;
  $('#t-lab').checked = !!S.labels; $('#t-ekg').checked = !$('#ekg-card').hidden;
  $('#t-tor').onchange = e => { S.showTorso = e.target.checked; }; $('#t-ekg').onchange = e => { $('#ekg-card').hidden = !e.target.checked; if (e.target.checked) requestAnimationFrame(drawCompare); }; $('#t-elec').onchange = e => { S.showElec = e.target.checked; };
  document.addEventListener('pointerdown', e => { if (!e.target.closest('.pop') && !e.target.closest('#pick-btn')) closePops(); });
  // phones: the display checkboxes fold into a Layers button (tap to open; tap elsewhere to close)
  $('#vis-tog').onclick = () => { const m = $('#maps'), on = !m.classList.contains('open'); m.classList.toggle('open', on); $('#vis-tog').setAttribute('aria-expanded', on); };
  document.addEventListener('pointerdown', e => { if (!e.target.closest('#maps')) { $('#maps').classList.remove('open'); $('#vis-tog').setAttribute('aria-expanded', false); } });
  // EKG card
  $('#card-x').onclick = () => { const c = $('#ekg-card'), big = !c.classList.contains('big'); c.classList.toggle('big', big); $('#src').hidden = !(big && S.img); $('#card-x').textContent = big ? '⤡' : '⤢'; requestAnimationFrame(() => { drawCompare(); drawOverlay(); }); };
  // phone: which lead the single-lead card shows
  // phone: one lead or all twelve in the small card (remembered on this device)
  // all twelve by default on desktop and sideways phones, one lead on upright phones; the choice is kept on this device
  S.grid12 = !PHONE.matches; try { const v = localStorage.getItem('conductionsim-12'); if (v != null) S.grid12 = v === '1'; } catch (e) {}
  const sync12 = () => { $('#ekg-card').classList.toggle('g12', !!S.grid12); $('#card-12').classList.toggle('on', !!S.grid12); $('#card-12').setAttribute('aria-pressed', !!S.grid12); };
  sync12(); $('#card-12').onclick = () => { S.grid12 = !S.grid12; try { localStorage.setItem('conductionsim-12', S.grid12 ? '1' : '0'); } catch (e) {} sync12(); requestAnimationFrame(drawCompare); };
  $('#lead-chips').innerHTML = LEADS.map(l => `<button data-l="${l}"${l === 'II' ? ' class="on"' : ''}>${l}</button>`).join('');
  $('#lead-chips').onclick = e => { const b = e.target.closest('button'); if (!b) return; S.oneLead = b.dataset.l; document.querySelectorAll('#lead-chips button').forEach(x => x.classList.toggle('on', x === b)); drawCompare(); };
  // lab
  // modules: Waves, Curves and Lead Lab show one at a time; the same button again turns it off
  // the ✕ closes a panel; on phones it minimises the sheet to its title bar instead (tap the bar to open it again)
  for (const [k, b, x] of [['waves', '#wv-btn', '#wv-x'], ['curves', '#cv-btn', '#cv-x'], ['lab', '#lab-btn', '#lab-x']]) {
    const sheet = $('#' + k), hd = sheet.querySelector('.lab-h');
    $(b).onclick = () => setModule(k);
    $(x).onclick = e => { e.stopPropagation(); if (PHONE.matches) minSheet(sheet, !sheet.classList.contains('min')); else if (curModule() === k) setModule(k); };
    hd.onclick = () => { if (sheet.classList.contains('min')) minSheet(sheet, false); };
  }
  syncMinBtns(); PHONE.addEventListener ? PHONE.addEventListener('change', syncMinBtns) : PHONE.addListener(syncMinBtns);
  bindLab(); bindCurves();
  window.addEventListener('resize', () => { drawStrip(); drawCompare(); drawOverlay(); });
  if (window.ResizeObserver) { let rq = 0; new ResizeObserver(() => { cancelAnimationFrame(rq); rq = requestAnimationFrame(() => { drawCompare(); drawStrip(); if (!$('#src').hidden) drawOverlay(); }); }).observe($('.cmpw')); }
  overlayRowDrag();
}
function togglePop(menu, btn) { const m = $(menu), open = m.hidden; closePops(); m.hidden = !open; $(btn).setAttribute('aria-expanded', open); }
function closePops() { for (const [m, b] of [['#pick-menu', '#pick-btn']]) { $(m).hidden = true; $(b).setAttribute('aria-expanded', false); } }
const MODE_NAME = { wave: 'Wave', act: 'Activation', rep: 'Repolarization', cond: 'Conduction' };
function setMode(m) { S.mode = m; document.querySelectorAll('#maps-seg button').forEach(b => b.classList.toggle('on', b.dataset.m === m)); updateLegend(); }

// ---------------------------------------------------------------- EKG picker: upload + every stored example
const SAMPLES = [['ptbxl-08277-sinus', 'Sinus rhythm'], ['ptbxl-19859-avb1', 'First-degree AV block'], ['ptbxl-01222-wenckebach', 'Mobitz I (Wenckebach)'], ['ptbxl-10994-pac', 'Premature atrial complex'],
  ['ptbxl-00172-rbbb', 'Right bundle branch block'], ['ptbxl-00618-lbbb', 'Left bundle branch block'], ['ptbxl-00018-flutter', 'Atrial flutter'], ['ptbxl-19974-af-lbbb', 'Atrial fibrillation with LBBB'], ['vt', 'Ventricular tachycardia (synthetic)']];
const MOD_ORDER = ['normal', 'avb1', 'wenck', 'mobitz2', 'avb2', 'chb', 'lbbb', 'rbbb', 'lafb', 'er', 'af', 'afl', 'aflv', 'eat', 'avnrt', 'vt_rvot', 'vt_apex', 'vt_inf', 'pace_rv', 'pace_lbbap', 'pace_crt', 'pace_lbbap_lbbb'];
// the picker shows one example of each kind of rhythm, grouped; the modeled version where there is one (clean, and the
// heart shows exactly what makes the tracing). The other samples and variants stay loadable (links, saved settings) but
// are not listed.
const PICK_GROUPS = [['Normal', ['normal']],
  ['Bradyarrhythmias', ['avb1', 'wenck', 'mobitz2', 'avb2', 'chb']],
  ['Supraventricular arrhythmias', ['sample:ptbxl-10994-pac', 'af', 'afl', 'eat', 'avnrt']],
  ['Ventricular arrhythmias', ['vt_rvot', 'vt_apex']],
  ['Paced rhythms', ['pace_rv', 'pace_lbbap', 'pace_crt', 'pace_lbbap_lbbb']],
  ['Other', ['rbbb', 'lbbb', 'lafb', 'er']]];
function buildPicker() {
  const sel = $('#sel-demo'); sel.innerHTML = '<option value=""></option>';
  const add = (v, t) => { const o = document.createElement('option'); o.value = v; o.textContent = t; sel.appendChild(o); };
  const name = {}; for (const [n, t] of SAMPLES) { add('sample:' + n, t); name['sample:' + n] = t; } for (const k of MOD_ORDER) if (DEMOS[k]) { add(k, DEMOS[k].label); name[k] = DEMOS[k].label; }
  const box = $('#pick-list'), used = new Set(); box.innerHTML = '';
  const btn = v => { const b = document.createElement('button'); b.className = 'opt'; b.dataset.v = v; b.setAttribute('role', 'option');
    b.innerHTML = `<span>${esc(name[v])}</span>` + (v.startsWith('sample:') ? '<span class="tag">recorded</span>' : '');
    b.onclick = () => { closePops(); sel.value = v; sel.dispatchEvent(new Event('change')); }; box.appendChild(b); used.add(v); };
  const groups = PICK_GROUPS.map(([g, vs]) => [g, vs.filter(v => name[v])]);
  for (const [g, vs] of groups) { if (!vs.length) continue; const h = document.createElement('div'); h.className = 'grp'; h.textContent = g; box.appendChild(h); vs.forEach(btn); }
}
function syncPick() { const v = $('#sel-demo').value; document.querySelectorAll('#pick-menu .opt').forEach(b => b.classList.toggle('on', b.dataset.v === v)); const o = $('#sel-demo').selectedOptions[0]; if (v && o) setPick(o.textContent); pickRateName(); }
function setPick(t) { $('#pick-name').textContent = t; }

// ---------------------------------------------------------------- heart-rate slider (modeled rhythms only: a recording
// keeps the rate it was recorded at). It sets the ventricular rate; rhythms timed by the atria (2nd-degree block) or a
// flutter circuit scale those instead, so the conduction pattern stays the same. QT follows the rate (toEngine).
const BPM_MIN = 30, BPM_MAX = 220;
function scenRate(sc) {
  if (!sc) return 70;
  if (sc.rhythm === 'chb' && labTracks(sc)) return sc.atrialRate || 78;   // paced, tracking the sinus P waves
  if (sc.rhythm === 'afl' && !sc.ratios) return 60000 / ((sc.flutterCL || 220) * (sc.ratio || 2));
  return sc.hr || 70;
}
function scenWithRate(sc, hr) {
  const o = Object.assign({}, sc), f = hr / scenRate(sc);
  if (['wenck', 'mobitz2', 'avb2'].includes(sc.rhythm)) o.atrialRate = (sc.atrialRate || 80) * f;
  if (sc.rhythm === 'chb' && labTracks(sc)) { o.atrialRate = (sc.atrialRate || 78) * f; return o; }
  if (sc.rhythm === 'afl') o.flutterCL = Math.max(150, Math.min(400, (sc.flutterCL || 220) / f));
  o.hr = hr; return o;
}
function syncBpm() {
  const box = $('#bpm'); if (!box) return; box.hidden = !!S.rec || !S.scen;
  if (box.hidden || S.bpmDrag) return;
  const v = Math.round(scenRate(S.scen)); $('#bpm-in').value = Math.max(BPM_MIN, Math.min(BPM_MAX, v)); $('#bpm-val').textContent = v;
  paintBpm();
}
function paintBpm() { const i = $('#bpm-in'); i.style.setProperty('--f', ((i.value - BPM_MIN) / (BPM_MAX - BPM_MIN) * 100) + '%'); }
function bindBpm() {
  const inp = $('#bpm-in'); if (!inp) return; let pend = null, busy = false;
  const apply = () => {
    if (busy || pend == null || !S.scen || S.rec) return; const hr = pend; pend = null; busy = true;
    const frac = S.timeline ? S.t / S.timeline.dur : 0, sc = scenWithRate(S.scen, hr);
    if (S.ectopic) S.ectopic.prev = scenWithRate(S.ectopic.prev, hr);
    runScenario(sc, { keepTimeline: true, fromPick: !!S.ectopic }); buildTimeline(); drawStrip(); drawCompare(); pickRateName();
    if (S.timeline) S.t = frac * S.timeline.dur;
    busy = false; if (pend != null) requestAnimationFrame(apply);
  };
  inp.addEventListener('input', () => { S.bpmDrag = true; $('#bpm-val').textContent = inp.value; paintBpm(); pend = +inp.value; requestAnimationFrame(apply); });
  inp.addEventListener('change', () => { S.bpmDrag = false; pend = +inp.value; apply(); syncBpm(); });
}

function applyPanel() { const sc = scenarioFromPanel(); const keep = !!S.rec; runScenario(sc, { keepTimeline: keep, fromPick: !!S.ectopic }); if (!keep) buildTimeline(); drawStrip(); }
function stepBeat(d) { const TL = S.timeline; if (!TL) return; const v = S.sim ? S.sim.vmin / 1000 : 0; const starts = TL.onsets.map(o => o - v - 0.02); let k = starts.findIndex(s => s > S.t + 1e-3); if (d > 0) S.t = k >= 0 ? starts[k] : starts[0]; else { k = (k < 0 ? starts.length : k) - 2; S.t = Math.max(0, starts[Math.max(0, k)]); } S.playing = false; syncPlay(); }

// ================================================================ v2: pacing, conduction data, legend
// Right-atrial lead (RA appendage), sensing only: the ventricular leads fire an AV delay after each sensed P wave
// (atrial tracking, VDD/DDD), so paced beats can fuse with the heart's own AV conduction. It can track only an organised
// atrial rhythm: in AF and flutter the device stops tracking (mode switch) and paces the ventricles alone, as it does
// with no atrial lead. In second- and third-degree AV block the atria drive every paced beat and AV conduction stays
// blocked. Without the lead the pacing is ventricular only, not timed to the atria.
const NO_TRACK = ['af', 'afl', 'vt', 'avnrt', 'junctional', 'focal'];
function labTracks(sc) { sc = sc || S.scen; return !!(S.lab.ra && S.lab.mode !== 'off' && sc && !S.ectopic && !NO_TRACK.includes(sc.rhythm)); }
// the engine settings for a paced beat (pacing sources added later) and, where the atria set the timing, the timeline's rhythm
function trackedEngine(sc, e) {
  if (!labTracks(sc)) return { e: Object.assign({}, e, { vonly: true }) };
  if (['chb', 'wenck', 'mobitz2', 'avb2'].includes(sc.rhythm)) {
    const ar = sc.atrialRate || (sc.rhythm === 'chb' ? 78 : 80);
    return { e: Object.assign({}, e, { rhythm: 'sinus', focus: undefined, blocks: Object.assign({}, e.blocks, { AVN3: 1 }) }), tl: Object.assign({}, sc, { rhythm: 'sinus', hr: ar }) };
  }
  return { e };
}
// RA appendage: the anterosuperior tip of the right atrium, where an atrial lead is usually fixed
function raaNode() {
  if (S.raa != null) return S.raa; const H = S.H, A = H.A, P = H.pos, N = H.N;
  const c = [0, 0, 0]; let n = 0; for (let i = 0; i < N; i++) if (A.typ[i] === 4) { c[0] += P[3*i]; c[1] += P[3*i+1]; c[2] += P[3*i+2]; n++; }
  for (let k = 0; k < 3; k++) c[k] /= Math.max(1, n);
  const ant = norm(sub(H.electrodes.V2, H.Cv)), dir = norm([ant[0], ant[1] + 0.8, ant[2]]);
  let b = A.sa, bd = -Infinity; for (let i = 0; i < N; i++) if (A.typ[i] === 4) { const d = dot(sub([P[3*i], P[3*i+1], P[3*i+2]], c), dir); if (d > bd) { bd = d; b = i; } }
  return (S.raa = b);
}
// ms from the start of the beat (sinus-node firing or atrial focus) to the P wave reaching the RA appendage lead
function atrialSense(e) {
  const key = JSON.stringify([e.rhythm === 'atrial' ? e.focus : 'sa', S.prBase, S.orient]); if (S.senseKey === key) return S.senseT;
  const H = S.H, p = HE.baseParams(H, e); p.cv[H.CL.AVN] = 0; p.sources = e.rhythm === 'atrial' && e.focus ? [[e.focus[0], 0]] : HE.sinusSources(H);
  const t = HE.solve(H, p)[raaNode()]; S.senseKey = key; S.senseT = isFinite(t) ? t : 30; return S.senseT;
}
function labPace(e) {
  const L = S.lab; if (L.mode === 'off' || !S.H) return null;
  const g = labGeo(); if (!g) return null;
  // AV delay is timed to the first ventricular stimulus; VV > 0 = LV first, VV < 0 = RV first
  // LV latency: stimulus to capture from the epicardial (coronary-vein) electrode, through vein wall and fat; endocardial
  // RV pacing has little (<40 ms; van Stipdonk et al. 2015, Herweg et al. 2006/2010)
  const tV = labTracks() ? atrialSense(e) + L.av : 0, lvN = poleNode(L.vein, L.pole), lat = L.lat || 0;
  if (L.mode === 'lv') return [[lvN, tV + lat]];
  if (L.mode === 'rv') return rvSources(g, L.rv, tV);
  return [...rvSources(g, L.rv, tV + Math.max(0, L.vv)), [lvN, tV + Math.max(0, -L.vv) + lat]];
}
// Paced 12-lead read the way the CRT literature reads it (van Stipdonk, Wijers, Meine & Vernooy, J Atr Fibrillation
// 2015; van Deursen et al. 2014; Sweeney et al. 2010/2014). Net QRS area and peak R / S per lead over the paced QRS
// (stimulus artefacts skipped). LV only: V1 R (RBBB pattern) = LV free-wall capture; aVF negative = inferior /
// inferolateral, positive = anterior / anterolateral; the precordial transition gives the level (none or after V5 =
// basal, V4-V5 = mid, before V4 = apical). BiV: Sweeney's V1-V2 fusion types against the unpaced QRS: 1 = increased or
// dominant R; 2 = QS with a narrower QRS; 3 = QS with a wider QRS.
function pacedEcg(sim, ref) {
  if (!sim || !sim.ecg) return null; const Ld = sim.ecg.leads, a0 = Math.round(sim.vmin) + 3, a1 = Math.round(sim.vmax) + 12;
  const f = k => { const L = Ld[k]; let ar = 0, r = 0, sx = 0; for (let t = a0; t < a1 && t < L.length; t++) { const v = L[t]; ar += v; if (v > r) r = v; if (v < sx) sx = v; } return { ar, r, s: -sx }; };
  const m = {}; for (const k of LEADS) m[k] = f(k);
  const v1R = m.V1.r >= m.V1.s; let v1 = v1R ? (m.V1.s > 0.25 * m.V1.r ? 'Rs' : 'R') : (m.V1.r > 0.15 * m.V1.s ? 'rS' : 'QS');
  // a terminal R wave after the S (late right-ventricular activation, the RBBB pattern of left bundle branch area pacing)
  if (!v1R) { const L = Ld.V1; let tS = a0, mn = 0; for (let t = a0; t < a1 && t < L.length; t++) if (L[t] < mn) { mn = L[t]; tS = t; }
    let rp = 0; for (let t = tS; t < a1 && t < L.length; t++) rp = Math.max(rp, L[t]); if (rp > 0.2 * m.V1.s && rp > 0.015) v1 = v1 === 'rS' ? 'rSr′' : 'QR'; }
  const axis = Math.round(Math.atan2(m.aVF.ar, m.I.ar) / D2R), quad = (axis >= 0 ? (axis <= 90 ? 'left inferior' : 'right inferior') : (axis >= -90 ? 'left superior' : 'right superior'));
  let tr = 0; for (let k = 1; k <= 6; k++) if (m['V' + k].ar < 0 && (k > 1 || m.V1.ar < 0)) { if (k === 1) continue; tr = k; break; }
  const level = !tr || tr >= 6 ? 'basal' : tr >= 4 ? 'mid' : 'apical';
  const qrs = sim.vmax - sim.vmin, q0 = ref ? ref.vmax - ref.vmin : null;
  let fusion = null; if (ref) { const r0 = pacedEcgR(ref); fusion = (v1R || m.V1.r > r0 * 1.5 + 0.05) ? 1 : qrs < q0 ? 2 : 3; }
  return { v1, v1R, axis, quad, aVFneg: m.aVF.ar < 0, tr, level, qrs, fusion };
}
function pacedEcgR(sim) { const L = sim.ecg.leads.V1; let r = 0; for (let t = Math.round(sim.vmin); t < Math.round(sim.vmax) + 12 && t < L.length; t++) r = Math.max(r, L[t]); return r; }
// which lead each pacing source belongs to (1 = RV, 2 = LV), same order as labPace
function paceKinds() { const L = S.lab; if (L.mode === 'off') return []; const r = L.rv === 'lbbap' ? [1, 1] : [1]; return L.mode === 'lv' ? [2] : L.mode === 'rv' ? r : [...r, 2]; }
// the "RV lead" as pacing sources. LBBAP (Huang et al. 2017; Huang, Circulation 2025): the lead is screwed through the
// septum from the RV side until its tip lies under the left-septal endocardium, beyond the site of block in the left
// bundle. Nonselective LBB pacing, the usual result: the left bundle (here at its division into the fascicles) and the
// left-septal myocardium at the tip are captured together. Retrograde conduction up the left bundle to the His bundle and
// right bundle is not modelled (the right ventricle activates late, across the septum: the RBBB pattern in V1).
const lbbapOn = () => S.lab.mode !== 'off' && S.lab.mode !== 'lv' && S.lab.rv === 'lbbap';
function rvSources(g, rv, t) { if (rv === 'lbbap' && g.lbb != null) return [[g.rv.lbbap, t], [S.H.N + g.lbb, t]]; return [[g.rv[rv] ?? g.rvApex, t]]; }
// pacing artefacts: a 2 ms biphasic spike per stimulus, sign and size from the cathode -> anode direction projected on
// each lead axis (anode: RV coil / can region, approximated by the ventricular centroid)
function addSpikes(sim, pace) {
  const H = S.H, C = H.Cv, el = H.electrodes, c60 = 0.5, s60 = Math.sqrt(3) / 2;
  const ax = { I: [1, 0, 0], II: [c60, -s60, 0], III: [-c60, -s60, 0], aVR: [-0.866, 0.5, 0], aVL: [0.866, 0.5, 0], aVF: [0, -1, 0] };
  for (let k = 1; k <= 6; k++) { const e = el['V' + k]; ax['V' + k] = norm(sub(e, C)); }
  sim.spikeAt = [];
  for (const [n, t] of pace) { if (n >= H.N) continue;
    const d = norm(sub(C, [H.pos[3*n], H.pos[3*n+1], H.pos[3*n+2]])), b = Math.round(t); sim.spikeAt.push(b);
    for (const l of LEADS) { const L = sim.ecg.leads[l]; if (!L) continue; const a = 0.55 * (0.35 + 0.65 * Math.abs(dot(d, ax[l]))) * (dot(d, ax[l]) >= 0 ? 1 : -1);
      if (b >= 0 && b + 1 < L.length) { L[b] += a; L[b + 1] += a * 0.55; if (b + 2 < L.length) L[b + 2] -= a * 0.15; } }
  }
}
// local conduction velocity and, when paced, the origin of the wavefront reaching each ventricular node
function computeCond(e, pace) {
  const H = S.H, N = H.N, sim = S.sim, g = HE.gradients(H, sim.at), cv = new Float32Array(N);
  for (let i = 0; i < N; i++) { const m = Math.hypot(g[3*i], g[3*i+1], g[3*i+2]); cv[i] = m > 1e-6 ? Math.min(5, 1 / m) : 5; }
  if (sim.atAtr) { const ga = HE.gradients(H, sim.atAtr); for (let i = 0; i < N; i++) if (H.A.typ[i] >= 4) { const m = Math.hypot(ga[3*i], ga[3*i+1], ga[3*i+2]); cv[i] = m > 1e-6 ? Math.min(5, 1 / m) : 5; } }
  S.cond = { cv, origin: null, edge: null, share: null };
  if (!pace) return;
  const kinds = paceKinds(), groups = [];
  const intrinsic = e.vonly ? null : intrinsicSources(e); if (intrinsic) groups.push([0, intrinsic]);
  pace.forEach((x, k) => groups.push([kinds[k], [x]]));
  const fields = groups.map(([k, src]) => { const p = HE.baseParams(H, e); if (['focal', 'vt', 'chb'].includes(e.rhythm)) p.cv[H.CL.AVN] = 0; if (e.vonly) p.cv[H.CL.AVN] = 0; p.sources = src; return [k, HE.solve(H, p)]; });
  const origin = new Uint8Array(N), cnt = [0, 0, 0]; let nv = 0;
  for (let i = 0; i < N; i++) { if (H.A.typ[i] > 3) continue; let bk = 0, bt = Infinity; for (const [k, f] of fields) if (f[i] < bt) { bt = f[i]; bk = k; } origin[i] = bk; cnt[bk]++; nv++; }
  const edge = new Uint8Array(N);
  for (let i = 0; i < N; i++) { if (H.A.typ[i] > 3) continue; for (const j of H.nbr[i]) if (H.A.typ[j] <= 3 && origin[j] !== origin[i]) { edge[i] = 1; break; } }
  S.cond.origin = origin; S.cond.edge = edge; S.cond.share = cnt.map(c => c / Math.max(1, nv));
}
function intrinsicSources(e) {
  const H = S.H;
  if (e.rhythm === 'sinus') return HE.sinusSources(H);
  if (e.rhythm === 'atrial' && e.focus) return [[e.focus[0], 0]];
  if (['focal', 'vt', 'chb'].includes(e.rhythm) && e.focus) return e.focus.map(i => [i, 0]);
  if (e.rhythm === 'avnrt') return [[H.N + 3, 0]];
  return null;
}
function setCardLegend(m, ref) { $('#lg-ref').textContent = ref ? 'Unpaced' : ''; $('.sw.ref').style.display = ref ? '' : 'none';
  $('#lg-mod').textContent = ref ? 'Paced' : ''; $('.sw.mod').style.display = ref ? '' : 'none'; $('#card-qrs').textContent = ''; return;
  const q = S.meas && S.meas.ok ? Math.round(S.meas.qrs) : S.sim ? Math.round(S.sim.vmax - S.sim.vmin) : 0; $('#card-qrs').textContent = q ? `QRS ${q} ms` : ''; }
function updateLegend() {
  const box = $('#legend'), c = $('#legend-c'); if (!box || !S.sim) return;
  if (S.mode === 'wave') { box.hidden = true; return; }
  box.hidden = false; const x = c.getContext('2d'), H = c.height, sim = S.sim; $('#lg-key').innerHTML = ''; $('.lv', box).hidden = false;
  const set = (hi, mid, lo) => { $('#lg-hi').textContent = hi; $('#lg-mid').textContent = mid; $('#lg-lo').textContent = lo; };
  for (let y = 0; y < H; y++) { const f = 1 - y / (H - 1); let col;
    if (S.mode === 'act') col = ramp(RAMP_ACT, f); else if (S.mode === 'rep') col = ramp(RAMP_REP, f); else col = ramp(RAMP_CV, f);
    x.fillStyle = `rgb(${col.map(v => Math.round(v * 255)).join(',')})`; x.fillRect(0, y, c.width, 1); }
  if (S.mode === 'act') { const a = Math.round(sim.vmax - sim.vmin); set(a + ' ms', Math.round(a / 2) + '', '0'); }
  else if (S.mode === 'rep') { const Rg = repRanges(), r = Math.round, sw = f => `rgb(${ramp(RAMP_REP, f).map(v => r(v * 255)).join(',')})`;
    set(r(Rg.v1) + ' ms', r(Rg.v0) + '', r(Rg.a0) + ' ms');   // ms from P onset; ventricles above the gap, atria below
    $('#lg-key').innerHTML = `<span><i style="background:${sw(0.85)}"></i>Ventricles ${r(Rg.v0)}–${r(Rg.v1)}</span><span><i style="background:${sw(0.15)}"></i>Atria ${r(Rg.a0)}–${r(Rg.a1)}</span>`; }
  else if (S.cond && S.cond.origin) { $('.lv', box).hidden = true; c.style.display = 'none';
    $('#lg-key').innerHTML = [['o-int', 'Intrinsic'], ['o-rv', S.lab.rv === 'lbbap' ? 'LBBAP' : 'RV'], ['o-lv', 'LV']].filter((_, k) => S.cond.share[k] > 0).map(([k, t]) => `<span><i class="${k}"></i>${t}</span>`).join('') + '<span><i style="background:#fff7e0"></i>Fusion</span>'; return; }
  else { const inv = f => (0.15 * Math.pow(2.5 / 0.15, f)).toFixed(1); set(inv(1) + ' m/s', inv(0.5), inv(0) + ' m/s'); }
  c.style.display = '';
}

// ================================================================ Lead Lab
// LV veins as positions around the LV short axis (u: 0 = inferoseptal ... 5 = anteroseptal, through the free wall,
// the course of the coronary sinus and great cardiac vein), poles of a quadripolar lead by apico-basal level (zn, 0 apex .. 100 base)
// Coronary venous anatomy (Singh et al., JACC 2005; Alkhouli et al., JACC Intv 2022). The coronary sinus lies in the
// left atrioventricular groove, roof against the left atrium, and drains into the posteromedial right atrium; the
// valve of Vieussens / vein of Marshall, where the CS becomes the great cardiac vein, lies ~38 mm (median; IQR
// 29-45) from the ostium. The venous ring from the CS ostium (origin of the middle cardiac vein) to the anterior
// interventricular vein divides into three equal segments, posterior, lateral and anterior; the long axis into basal,
// mid and apical thirds. Each vein is set by where it leaves the ring (s: 0 = CS ostium ... 1 = AIV) and runs down
// the LV base to apex at that position. MCV in the posterior and AIV in the anterior interventricular groove; the
// left posterior (posterolateral) vein drains mostly into the GCV, just past the valve of Vieussens, from the
// posterior segment; the left marginal vein from the middle of the lateral segment; the anterolateral vein from the
// start of the anterior segment.
// The middle cardiac and anterior interventricular veins are not offered: LV pacing from them often captures the RV or
// RVOT and is flagged as inappropriate lead placement (van Stipdonk et al. 2015)
const VEINS = [['pl', 'Posterolateral', 0.3], ['lat', 'Lateral', 0.5], ['al', 'Anterolateral', 0.7]];
const CS_VV_MM = 38;     // CS ostium -> valve of Vieussens (CS / GCV junction), cadaveric median (Alkhouli 2022)
const VEN_SEG = s => s < 1 / 3 ? 'posterior' : s < 2 / 3 ? 'lateral' : 'anterior';
const LONG_SEG = zn => zn < 100 / 3 ? 'apical' : zn < 200 / 3 ? 'mid' : 'basal';
// quadripolar LV lead electrodes, mm from the tip (D1) along the lead: Abbott Quartet 1458Q, rings at 20, 30 and 47 mm
// (D1-M2 20, M2-M3 10, M3-P4 17; Shetty et al., Europace 2011). The tip sits at the junction of the apical and mid thirds of the LV (zn LV_TIP_ZN)
const POLES = [['D1', 0], ['M2', 20], ['M3', 30], ['P4', 47]];
const LV_TIP_ZN = 30;
const VNAME = Object.fromEntries(VEINS.map(v => [v[0], v[1]]));
// RV lead sites: the apex, the RV side of the septum at three levels (zn), and left bundle branch area pacing (LBBAP),
// the lead through the septum to the left bundle. Paced QRS in AV block (Yang et al. 2024): RV apex 165, RV septum 148,
// LBBAP 114 ms; this model, complete heart block: 151, 139 (mid septum), 118
const RV_SITES = [['apex', 'Apex'], ['lsep', 'Low septum', 25], ['msep', 'Mid septum', 50], ['hsep', 'High septum', 75], ['lbbap', 'LBBAP']];
function labGeo() {
  if (S.lab.geo) return S.lab.geo;
  const H = S.H, A = H.A, P = H.pos, N = H.N, V = G.P, sn = A.snode;
  const cen = f => { const c = [0, 0, 0]; let n = 0; for (let i = 0; i < N; i++) if (f(i)) { c[0] += P[3*i]; c[1] += P[3*i+1]; c[2] += P[3*i+2]; n++; } return n ? c.map(v => v / n) : null; };
  const isLV = i => A.typ[i] <= 3 && A.seg[i] >= 1 && A.seg[i] <= 17;
  const base = cen(i => isLV(i) && A.zn[i] > 88), apex = cen(i => isLV(i) && A.zn[i] < 8); if (!base || !apex) return null;
  const ax = norm(sub(base, apex)); let e1 = norm(sub([0, 0, 1], ax.map(v => v * ax[2]))); const e2 = cross(ax, e1);
  const angP = p => { const d = sub(p, apex); return Math.atan2(dot(d, e2), dot(d, e1)); };
  const radP = p => { const d = sub(p, apex), h = dot(d, ax); return Math.hypot(...sub(d, ax.map(v => v * h))); };
  const wrap = a => { while (a > Math.PI) a -= 2 * Math.PI; while (a < -Math.PI) a += 2 * Math.PI; return a; };
  // outer (epicardial) surface: surface-mesh vertices on ventricular nodes, and on atrial nodes
  const vS = [], aS = []; for (let v = 0; v < G.nv; v++) { const i = sn[v]; if (i < 0 || i >= N) continue; (A.typ[i] <= 3 ? vS : aS).push(v); }
  const vp = v => [V[3*v], V[3*v+1], V[3*v+2]];
  const vA = vS.map(v => angP(vp(v))), vR = vS.map(v => radP(vp(v))), vZ = vS.map(v => A.zn[sn[v]]);
  // interventricular grooves: the two ends of the LV free wall's arc on the surface (mid-ventricle), the posterior one
  // on the inferior side (segment 9-10), the anterior one by segments 7-8
  const segAng = sg => { let x = 0, y = 0; for (let i = 0; i < N; i++) if (A.typ[i] <= 3 && A.seg[i] === sg && A.trans[i] < 30) { const a = angP([P[3*i], P[3*i+1], P[3*i+2]]); x += Math.cos(a); y += Math.sin(a); } return Math.atan2(y, x); };
  const lat = segAng(11) * 0.5 + segAng(12) * 0.5, inf = segAng(10);
  const fw = []; vS.forEach((v, k) => { if (A.typ[sn[v]] === 1 && vZ[k] > 30 && vZ[k] < 75) fw.push(wrap(vA[k] - lat)); }); fw.sort((x, y) => x - y);
  const lo = fw[Math.floor(fw.length * 0.01)], hi = fw[Math.floor(fw.length * 0.99)], postSide = wrap(inf - lat) < 0;
  const thPost = lat + (postSide ? lo : hi), thAnt = lat + (postSide ? hi : lo);
  const thOf = s => thPost + (thAnt - thPost) * s;           // ring parameter -> angle (before arc-length correction)
  // outermost ventricular surface point near angle th and level zn (the epicardium where a vein runs)
  const surf = (th, zn) => { let best = -1, br = -1;
    for (const w of [4, 7, 12]) { for (let k = 0; k < vS.length; k++) { if (Math.abs(vZ[k] - zn) > 3.5) continue; const d = Math.abs(wrap(vA[k] - th)) * vR[k]; if (d < w && vR[k] - d * 0.3 > br) { br = vR[k] - d * 0.3; best = k; } } if (best >= 0) break; }
    return best < 0 ? null : vS[best]; };
  const outV = (v, mm) => { const p = vp(v), d = sub(p, apex), h = dot(d, ax), r = norm(sub(d, ax.map(q => q * h))); return [p[0] + r[0] * mm, p[1] + r[1] * mm, p[2] + r[2] * mm]; };
  // AV groove at angle th: the top of the ventricular surface there, its nearest atrial surface point, the vein between
  // them and slightly proud of the wall (the CS sits in epicardial fat)
  const grooveAt = th => { let best = -1, bz = -1; for (let k = 0; k < vS.length; k++) { const d = Math.abs(wrap(vA[k] - th)) * vR[k]; if (d < 5 && vZ[k] > bz) { bz = vZ[k]; best = k; } }
    if (best < 0) return null; const top = vp(vS[best]); let ab = null, ad = Infinity; for (const v of aS) { const q = vp(v), d = Math.hypot(...sub(q, top)); if (d < ad) { ad = d; ab = q; } }
    const m = ab && ad < 14 ? [0, 1, 2].map(j => top[j] * 0.6 + ab[j] * 0.4) : top; const d = sub(m, apex), h = dot(d, ax), r = norm(sub(d, ax.map(q => q * h)));
    return [0, 1, 2].map(j => m[j] + r[j] * 2.5); };
  let ring = []; for (let k = 0; k <= 60; k++) { const q = grooveAt(thOf(k / 60)); if (q) ring.push(q); }
  for (let r = 0; r < 4; r++) ring = ring.map((p, k) => k === 0 || k === ring.length - 1 ? p : [0, 1, 2].map(j => (ring[k - 1][j] + 2 * p[j] + ring[k + 1][j]) / 4));
  const cum = [0]; for (let k = 1; k < ring.length; k++) cum.push(cum[k - 1] + Math.hypot(...sub(ring[k], ring[k - 1])));
  const ringLen = cum[cum.length - 1];
  // arc-length parameter -> ring point / angle (Singh's equal segments are equal lengths of the ring)
  const ringAt = s => { const t = s * ringLen; let k = 1; while (k < cum.length - 1 && cum[k] < t) k++; const f = (t - cum[k - 1]) / Math.max(1e-6, cum[k] - cum[k - 1]); return [0, 1, 2].map(j => ring[k - 1][j] + (ring[k][j] - ring[k - 1][j]) * Math.min(1, Math.max(0, f))); };
  const ringTh = s => angP(ringAt(s));
  // coronary-sinus ostium: in the right atrium at the crux, i.e. the RA wall node nearest the ring's posterior end
  const crux = ring[0]; let os = -1, od = Infinity; for (let i = 0; i < N; i++) if (A.typ[i] === 4) { const d = Math.hypot(P[3*i] - crux[0], P[3*i+1] - crux[1], P[3*i+2] - crux[2]); if (d < od) { od = d; os = i; } }
  // each vein: its takeoff on the ring, then down the wall at that angle; poles = the myocardial node under each electrode
  const veins = {}, nodes = {};
  for (const [v, , s0] of VEINS) { const th = ringTh(s0), path = [], at = {};
    // the vein from the groove down to the tip level, smoothed (the lead lies in it)
    let raw = []; for (let z = 92; z >= LV_TIP_ZN - 0.01; z -= 2) { const w = surf(th, z); if (w != null) raw.push(outV(w, 2.2)); }
    for (let r = 0; r < 3; r++) raw = raw.map((p, k) => k === 0 || k === raw.length - 1 ? p : [0, 1, 2].map(j => (raw[k - 1][j] + 2 * p[j] + raw[k + 1][j]) / 4));
    path.push(...raw);
    // electrodes by distance back up the vein from the tip
    const back = mm => { let left = mm; for (let k = raw.length - 1; k > 0; k--) { const a = raw[k], b = raw[k - 1], L = Math.hypot(...sub(b, a)); if (L >= left) return [0, 1, 2].map(j => a[j] + (b[j] - a[j]) * left / L); left -= L; } return raw[0]; };
    nodes[v] = {}; for (const [pl, mm] of POLES) { const q = back(mm); let i = -1, bd = Infinity;
      for (let j = 0; j < N; j++) if ((A.typ[j] === 1 || A.typ[j] === 3) && A.seg[j] >= 1 && A.seg[j] <= 17) { const d = Math.hypot(P[3*j] - q[0], P[3*j+1] - q[1], P[3*j+2] - q[2]); if (d < bd) { bd = d; i = j; } }
      nodes[v][pl] = i; at[pl] = q; }
    veins[v] = { s: s0, th, path, poles: at, seg: VEN_SEG(Math.min(0.999, s0)) }; }
  // distance along the ring from the ostium to the valve of Vieussens, as a ring parameter
  const sVV = Math.min(1, (CS_VV_MM - Math.hypot(...sub([P[3*os], P[3*os+1], P[3*os+2]], ring[0]))) / ringLen);
  // RV lead sites
  let rvApex = -1, rz = 1e9; for (let i = 0; i < N; i++) if (A.seg[i] === 22 && A.endo[i] && A.zn[i] < rz) { rz = A.zn[i]; rvApex = i; }
  if (rvApex < 0) for (let i = 0; i < N; i++) if (A.typ[i] === 2 && A.zn[i] < rz) { rz = A.zn[i]; rvApex = i; }
  // RV-side septal surface (septal nodes on the RV endocardium): the node nearest the middle of a band at each level
  const nearC = (f) => { const c = cen(f); if (!c) return -1; let b = -1, bd = Infinity; for (let i = 0; i < N; i++) if (f(i)) { const d = (P[3*i] - c[0]) ** 2 + (P[3*i+1] - c[1]) ** 2 + (P[3*i+2] - c[2]) ** 2; if (d < bd) { bd = d; b = i; } } return b; };
  const rv = { apex: rvApex };
  for (const [k, , zn] of RV_SITES) if (zn != null) { const n = nearC(i => A.typ[i] === 3 && A.endo[i] === 2 && Math.abs(A.zn[i] - zn) < 6); rv[k] = n >= 0 ? n : rvApex; }
  // LBBAP: the target is the left bundle just beyond its trunk (~1 cm below the His bundle), where it divides into the
  // fascicles; the lead tip is the left-septal (LV endocardial) node there, and it enters the septum at the RV-side
  // node nearest the tip
  let lbb = null; { const into = {}, out = {}; for (let k = 0; k < A.cs_e.length; k += 2) { const a = A.cs_e[k], b = A.cs_e[k + 1], c = A.cs_c[k / 2]; (out[a] = out[a] || []).push(c); (into[b] = into[b] || []).push(c); }
    for (const n in into) if (into[n].includes(4) && (out[n] || []).some(c => c >= 5 && c <= 7)) { lbb = +n; break; } }
  let lbbEntry = null;
  if (lbb != null) { const q = [H.cpos[3*lbb], H.cpos[3*lbb+1], H.cpos[3*lbb+2]], nearest = f => { let b = -1, bd = Infinity; for (let i = 0; i < N; i++) if (f(i)) { const d = (P[3*i] - q[0]) ** 2 + (P[3*i+1] - q[1]) ** 2 + (P[3*i+2] - q[2]) ** 2; if (d < bd) { bd = d; b = i; } } return b; };
    rv.lbbap = nearest(i => A.typ[i] === 3 && A.endo[i] === 1); lbbEntry = nearest(i => A.typ[i] === 3 && A.endo[i] === 2); }
  if (rv.lbbap == null || rv.lbbap < 0) { rv.lbbap = rv.msep; lbb = null; }
  // the coronary venous tree for display (venogram-style, colour per vein as in CRT teaching): CS from the ostium to the
  // valve of Vieussens, great cardiac vein on to the anterior interventricular groove, and each branch from its takeoff
  // down the wall (middle cardiac vein and AIV to near the apex)
  const branch = (s0, zEnd) => { const th = ringTh(s0); let raw = [ringAt(s0)]; for (let z = 92; z >= zEnd; z -= 2) { const w = surf(th, z); if (w != null) raw.push(outV(w, 1.8)); }
    for (let r = 0; r < 3; r++) raw = raw.map((p, k) => k === 0 || k === raw.length - 1 ? p : [0, 1, 2].map(j => (raw[k - 1][j] + 2 * p[j] + raw[k + 1][j]) / 4)); return raw; };
  const span = (a, b) => { const o = []; for (let q = a; q <= b + 1e-6; q += 0.01) o.push(ringAt(Math.min(b, q))); return o; };
  // two colours only: the veins offered as lead sites (and the CS / great cardiac vein the lead travels through) yellow, which stands out,
  // the rest dark blue-grey
  const ACC = [1, 0.84, 0.25], OFF = [0.3, 0.36, 0.44];
  const tree = [
    { n: 'Coronary sinus', c: ACC, w: 3.6, pts: [[P[3*os], P[3*os+1], P[3*os+2]], ...span(0, sVV)] },
    { n: 'Great cardiac vein', c: ACC, w: 2.9, pts: span(sVV, 1) },
    { n: 'Middle cardiac vein', c: OFF, w: 2.3, pts: branch(0, 10) },
    { n: 'Posterior vein', c: OFF, w: 1.9, pts: branch(0.15, 24) },
    { n: 'Posterolateral vein', c: ACC, w: 2.0, pts: veins.pl ? [ringAt(veins.pl.s), ...branch(veins.pl.s, 22).slice(1)] : [] },
    { n: 'Lateral vein', c: ACC, w: 2.0, pts: branch(0.5, 22) },
    { n: 'Anterolateral vein', c: ACC, w: 1.9, pts: branch(0.7, 24) },
    { n: 'Anterior interventricular vein', c: OFF, w: 2.3, pts: branch(1, 10) } ];
  return (S.lab.geo = { rvApex, rv, lbb, lbbEntry, nodes, veins, ring, ringAt, ringLen, sVV, os, apex, ax, tree });
}
// transvenous route shared by both leads, from the model's own anatomy: down the superior vena cava (the centre line
// of the vessel mesh just above the right atrium), into the RA cavity; and the tricuspid valve, the middle of the ring
// where right-atrial wall meets right-ventricular wall
function venousRoute() {
  if (S.lab.vroute) return S.lab.vroute;
  const H = S.H, A = H.A, P = H.pos, N = H.N, V = G.P, sn = A.snode;
  const cen = f => { const c = [0, 0, 0]; let n = 0; for (let i = 0; i < N; i++) if (f(i)) { c[0] += P[3*i]; c[1] += P[3*i+1]; c[2] += P[3*i+2]; n++; } return n ? c.map(v => v / n) : null; };
  const ra = cen(i => A.typ[i] === 4), rvCav = cen(i => A.typ[i] === 2 && A.endo[i]);
  let raTop = -1e9; for (let i = 0; i < N; i++) if (A.typ[i] === 4 && P[3*i+1] > raTop) raTop = P[3*i+1];
  // SVC: vessel-mesh vertices in a slab, close to the RA (the aorta and pulmonary trunk lie well to the left)
  const svcAt = y => { let x = 0, z = 0, n = 0; for (let v = 0; v < G.nv; v++) if (sn[v] < 0 && Math.abs(V[3*v+1] - y) < 3 && Math.hypot(V[3*v] - ra[0], V[3*v+2] - ra[2]) < 20) { x += V[3*v]; z += V[3*v+2]; n++; }
    return n > 8 ? [x / n, y, z / n] : null; };
  const s1 = svcAt(raTop + 8) || [ra[0] + 6, raTop + 8, ra[2] + 6], s2 = svcAt(raTop + 26) || [s1[0], raTop + 26, s1[2]];
  const up = norm(sub(s2, s1)), svcTop = [0, 1, 2].map(k => s1[k] + up[k] * 45), junction = [0, 1, 2].map(k => s1[k] - up[k] * 6);
  // tricuspid annulus: midpoints of touching RA/RV wall nodes, the outliers (septal contacts) trimmed around the median
  const mids = []; const rvN = []; for (let i = 0; i < N; i++) if (A.typ[i] === 2 || A.typ[i] === 3) rvN.push(i);
  for (let i = 0; i < N; i++) if (A.typ[i] === 4) for (const j of rvN) { const d = Math.hypot(P[3*i] - P[3*j], P[3*i+1] - P[3*j+1], P[3*i+2] - P[3*j+2]); if (d < 3.2) { mids.push([0, 1, 2].map(k => (P[3*i+k] + P[3*j+k]) / 2)); break; } }
  const med = [0, 1, 2].map(k => { const a = mids.map(q => q[k]).sort((x, y) => x - y); return a[a.length >> 1]; });
  const keep = mids.filter(q => Math.hypot(...sub(q, med)) < 18), tv = keep.length ? [0, 1, 2].map(k => keep.reduce((a, q) => a + q[k], 0) / keep.length) : med;
  return (S.lab.vroute = { svcTop, junction, ra, tv, rvCav });
}
function poleNode(v, pl) { return labGeo().nodes[v][pl]; }
// lead bodies as point sprites: CS lead from the coronary-sinus ostium round the AV groove and down the vein; RV lead
// from the SVC through the right atrium to the RV apex
function buildLeadGeom() {
  const L = S.lab; if ((L.mode === 'off' && !L.open) || !S.H) { G.lead.n = 0; G.venLab = null; if (S.H) syncVenLabels(); return; }
  const g = labGeo(), H = S.H, A = H.A, P = H.pos, pts = [], col = [], sz = []; G.leadPath = {};
  // coronary venous tree (behind the leads), with its labels
  G.venLab = null;
  if (L.open && g.tree) { G.venLab = [];
    for (const t of g.tree) { const q = t.pts; if (q.length < 2) continue; const c = LT ? t.c.map(v => v * 0.8) : t.c;
      for (let k = 1; k < q.length; k++) { const a = q[k - 1], b = q[k], n = Math.max(1, Math.ceil(Math.hypot(...sub(b, a)) / 0.6)), f0 = k / q.length;
        for (let j = 0; j < n; j++) { const f = j / n; pts.push(a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f); col.push(...c); sz.push(t.w * (1 - 0.45 * f0)); } }
      G.venLab.push([t.n, q[Math.floor(q.length * 0.55)], c]); } }
  if (L.mode === 'off') { const p = new Float32Array(pts), c = new Float32Array(col), s = new Float32Array(sz);
    for (const [b, d] of [[G.lead.p, p], [G.lead.c, c], [G.lead.s, s]]) { gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, d, gl.DYNAMIC_DRAW); }
    G.lead.n = sz.length; syncVenLabels(); return; }
  const line = (poly, c, s) => { for (let k = 1; k < poly.length; k++) { const a = poly[k - 1], b = poly[k], n = Math.max(1, Math.ceil(Math.hypot(...sub(b, a)) / 0.8));
    for (let q = 0; q < n; q++) { const f = q / n; pts.push(a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f); col.push(...c); sz.push(s); } } };
  const smooth = (poly, it) => { let q = poly; for (let r = 0; r < it; r++) q = q.map((p, k) => k === 0 || k === q.length - 1 ? p : [0, 1, 2].map(j => (q[k - 1][j] + 2 * p[j] + q[k + 1][j]) / 4)); return q; };
  // CS lead
  if (L.mode !== 'rv') {
  const VR = venousRoute(), osP = [P[3*g.os], P[3*g.os+1], P[3*g.os+2]], vn = g.veins[L.vein];
  // down the SVC, across the RA cavity to the coronary-sinus ostium (posteromedial RA, at the crux), along the CS and
  // great cardiac vein in the AV groove to the vein's takeoff, then down the vein toward the apex
  const poly = [VR.svcTop, VR.junction, [0, 1, 2].map(k => VR.ra[k] * 0.6 + osP[k] * 0.4), osP];
  for (let s = 0; s <= vn.s + 1e-6; s += 0.025) poly.push(g.ringAt(s));
  if (vn.s > 0) poly.push(g.ringAt(vn.s));
  poly.push(...vn.path.slice(1));
  const csl = smooth(poly, 3); G.leadPath = { cs: csl }; line(csl, [0.55, 0.52, 0.47], 1.6);
  // electrodes; the pacing cathode bright
  for (const [pl] of POLES) { const p = vn.poles[pl], on = pl === L.pole; pts.push(...p); col.push(...(on ? PAL.cream : [0.78, 0.74, 0.66])); sz.push(on ? 4.6 : 3.0); }
  }
  if (L.mode === 'biv' || L.mode === 'rv') {
    const lb = L.rv === 'lbbap' && g.lbbEntry != null, rn = lb ? g.lbbEntry : (g.rv[L.rv] ?? g.rvApex);
    // down the SVC, through the RA cavity, across the tricuspid valve, then through the RV cavity to the chosen site;
    // LBBAP: on from the RV septal surface, perpendicular through the septum to the tip under the left-septal endocardium
    const VR = venousRoute(), lerp = (a, b, f) => [0, 1, 2].map(k => a[k] + (b[k] - a[k]) * f), pt = n => [P[3*n], P[3*n+1], P[3*n+2]];
    let rv = pt(rn); const inRA = lerp(VR.ra, VR.tv, 0.45), inRV = lerp(lerp(VR.tv, rv, 0.5), VR.rvCav, 0.5);
    let rvl = smooth([VR.svcTop, VR.junction, inRA, VR.tv, inRV, rv], 3);
    if (lb) { const tip = pt(g.rv.lbbap), pre = lerp(rv, sub(rv, sub(tip, rv)), 0.6); rvl = smooth([VR.svcTop, VR.junction, inRA, VR.tv, inRV, pre], 3).concat([rv, tip]); rv = tip; }
    (G.leadPath = G.leadPath || {}).rv = rvl; line(rvl, [(LT ? 0.59 : 0.72), (LT ? 0.22 : 0.5), (LT ? 0.47 : 0.68)], 1.6); pts.push(...rv); col.push(...PAL.cream); sz.push(4.6);
  }
  if (L.ra && L.mode !== 'off') {   // RA lead: down the SVC, screwed into the RA appendage
    const VR = venousRoute(), n = raaNode(), tip = [P[3*n], P[3*n+1], P[3*n+2]], mid = [0, 1, 2].map(k => VR.junction[k] * 0.45 + VR.ra[k] * 0.2 + tip[k] * 0.35);
    const ral = smooth([VR.svcTop, VR.junction, mid, tip], 3); G.leadPath.ra = ral; line(ral, [(LT ? 0.396 : 0.514), (LT ? 0.482 : 0.58), (LT ? 0.514 : 0.588)], 1.6); pts.push(...tip); col.push(...PAL.cream); sz.push(4.6);
  }
  const p = new Float32Array(pts), c = new Float32Array(col), s = new Float32Array(sz);
  for (const [b, d] of [[G.lead.p, p], [G.lead.c, c], [G.lead.s, s]]) { gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, d, gl.DYNAMIC_DRAW); }
  G.lead.n = sz.length; syncVenLabels();
}
// DOM labels for the venous tree, placed each frame in draw()
function syncVenLabels() {
  const lg = $('#lab-ven'), rgb = c => `rgb(${c.map(v => Math.round(v * 255)).join(',')})`, cs = [...new Set((G.venLab || []).map(x => rgb(x[2])))];
  if (lg) lg.innerHTML = G.venLab && cs.length === 2 ? `<span><i style="background:${cs[0]}"></i>Accessible veins</span><span><i style="background:${cs[1]}"></i>Other veins</span>` : '';
  const box = $('#labels'); (G.venEls || []).forEach(e => e.remove()); G.venEls = [];
  if (!G.venLab) return;
  G.venEls = G.venLab.map(([t, , c]) => { const d = document.createElement('div'); d.className = 'lab vlab'; d.textContent = t; d.style.borderLeftColor = `rgb(${c.map(v => Math.round(v * 255)).join(',')})`; box.appendChild(d); return d; });
}
// metrics for a simulation's activation field
function actMetrics(at) {
  // intraventricular dyssynchrony: LV lateral wall vs septum; interventricular: ventricular electrical uncoupling (VEU),
  // mean LV minus mean RV epicardial activation time (Ploux et al. 2013, cited in van Stipdonk et al. 2015)
  const A = S.H.A; let vmin = Infinity, vmax = -Infinity, lmin = Infinity, lmax = -Infinity, ls = 0, ln = 0, ss = 0, sn = 0, lw = 0, lwn = 0, rw = 0, rwn = 0;
  const LAT = new Set([5, 6, 11, 12, 16]), SEP = new Set([2, 3, 8, 9, 14]);
  for (let i = 0; i < S.H.N; i++) { const t = at[i]; if (A.typ[i] > 3 || !isFinite(t)) continue; vmin = Math.min(vmin, t); vmax = Math.max(vmax, t);
    if (A.seg[i] >= 1 && A.seg[i] <= 17) { lmin = Math.min(lmin, t); lmax = Math.max(lmax, t); }
    if (A.trans[i] <= 30) { if (A.typ[i] === 1) { lw += t; lwn++; } else if (A.typ[i] === 2) { rw += t; rwn++; } }
    if (LAT.has(A.seg[i]) && A.trans[i] < 50) { ls += t; ln++; } if (SEP.has(A.seg[i]) && A.trans[i] > 50) { ss += t; sn++; } }
  return { qrs: vmax - vmin, lvat: lmax - lmin, lag: (ls / Math.max(1, ln)) - (ss / Math.max(1, sn)), inter: (lw / Math.max(1, lwn)) - (rw / Math.max(1, rwn)) };
}
function labUpdate() {
  if (!S.H) return;
  buildLeadGeom();
  const L = S.lab; $('#lab-btn').classList.toggle('live', L.mode !== 'off'); if (!L.open) return;
  const box = $('#lab-metrics'), cur = actMetrics(S.sim.at), ref = S.refSim ? actMetrics(S.refSim.at) : null;
  const cell = (k, v, r) => { const d = r == null ? '' : Math.round(v - r); return `<div><div class="k">${k}</div><div class="v">${Math.round(v)}</div><div class="d ${d === '' ? '' : d < 0 ? 'good' : d > 0 ? 'bad' : ''}">${d === '' ? 'ms' : (d > 0 ? '+' : '') + d + ' ms'}</div></div>`; };
  // QLV: from QRS onset to activation of the myocardium under the LV electrode in the unpaced rhythm; pacing where it is
  // latest (longest QLV) predicts response (Gold et al. 2011, in van Stipdonk et al. 2015)
  const iS = S.refSim || S.sim, qlv = iS.at[poleNode(L.vein, L.pole)] - iS.vmin;
  box.innerHTML = cell('QRS', cur.qrs, ref && ref.qrs) + cell('LV lat–sep', Math.abs(cur.lag), ref && Math.abs(ref.lag)) + `<div class="dyi" title="Dyssynchrony index: ventricular electrical uncoupling (VEU), mean LV minus mean RV epicardial activation time; positive = LV late (Ploux et al. 2013)"><div class="k">Dyssync. index</div><div class="v">${Math.round(cur.inter)}</div><div class="d">VEU ms${ref ? ' · was ' + Math.round(ref.inter) : ''}</div></div>`
    + `<div title="QRS onset to LV electrode activation, unpaced"><div class="k">QLV</div><div class="v">${isFinite(qlv) ? Math.round(qlv) : '–'}</div><div class="d">ms</div></div>`;
  // paced 12-lead readout
  const pe = L.mode === 'off' ? null : pacedEcg(S.sim, S.refSim), eb = $('#lab-ecg');
  if (!pe) eb.innerHTML = '';
  else { const chip = (k, v, t) => `<span title="${t || ''}"><i>${k}</i>${v}</span>`, ax = `${pe.axis > 0 ? '+' : ''}${pe.axis}°`;
    eb.innerHTML = chip('V1', pe.v1, pe.v1R ? 'dominant R: LV free-wall contribution' : /r′|QR/.test(pe.v1) ? 'terminal R: the right ventricle activates late (RBBB pattern), as expected with LBBAP' : 'no dominant R') + chip('Axis', ax, pe.quad)
      + (L.mode === 'lv' ? chip('Transition', pe.tr ? 'V' + pe.tr : 'none', `${pe.level} lead position by the precordial transition`) + chip('Site', `${pe.level}, ${pe.aVFneg ? 'inferior' : 'anterior'}`, 'van Deursen 2014: aVF and precordial transition')
        : L.mode === 'biv' && pe.fusion ? chip('Fusion', 'type ' + pe.fusion, ['', 'increased or dominant R in V1-V2', 'QS with a narrower QRS', 'QS with a wider QRS'][pe.fusion] + ' (Sweeney 2014)') : ''); }
  const sh = S.cond && S.cond.share ? S.cond.share : [1, 0, 0], el = $('#lab-share').children; for (let k = 0; k < 3; k++) el[k].style.width = (sh[k] * 100).toFixed(1) + '%';
  syncLabUI(); labSuggest();
}
function syncLabUI() {
  const L = S.lab;
  document.querySelectorAll('#lab-vein button').forEach(b => b.classList.toggle('on', b.dataset.v === L.vein));
  document.querySelectorAll('#lab-pole button').forEach(b => b.classList.toggle('on', b.dataset.v === L.pole));
  // Singh's segmental name for each electrode (venous segment x long-axis third), as a tooltip
  { const vn = S.H && labGeo() && labGeo().veins[L.vein]; if (vn) { document.querySelectorAll('#lab-pole button').forEach(b => { const z = S.H.A.zn[labGeo().nodes[L.vein][b.dataset.v]]; b.title = `${LONG_SEG(z)}-${vn.seg} LV`; });
    document.querySelectorAll('#lab-vein button').forEach(b => { const w = labGeo().veins[b.dataset.v]; if (w) b.title = `${w.seg} segment`; }); } }
  document.querySelectorAll('#lab-rv button').forEach(b => b.classList.toggle('on', b.dataset.v === L.rv));
  document.querySelectorAll('#lab-mode button').forEach(b => b.classList.toggle('on', b.dataset.v === L.mode));
  document.querySelectorAll('#lab-lat button').forEach(b => b.classList.toggle('on', +b.dataset.v === (L.lat || 0)));
  $('#lab-av').value = L.av; $('#lab-av-v').textContent = L.av + ' ms'; $('#lab-vv').value = L.vv; $('#lab-vv-v').textContent = (L.vv > 0 ? 'LV ' : L.vv < 0 ? 'RV ' : '') + Math.abs(L.vv) + ' ms';
  document.querySelectorAll('#lab-ra button').forEach(b => b.classList.toggle('on', (b.dataset.v === 'on') === !!L.ra));
  const trk = labTracks(); $('#lab-av-row').hidden = !L.ra;
  if (L.ra && !trk) $('#lab-av-v').textContent = L.mode === 'off' ? 'off' : 'no P';
  $('#lab-av-row').title = L.ra && !trk && L.mode !== 'off' ? 'No organised atrial rhythm to track: the ventricles are paced alone (mode switch)' : 'Sensed P wave to ventricular pacing';
  const on = L.mode !== 'off'; for (const id of ['#lab-av', '#lab-vv']) $(id).disabled = !on; $('#lab-av').disabled = !trk; $('#lab-vv').disabled = L.mode !== 'biv';
  if (L.sugK) $('#lab-sug').innerHTML = L.sugK === labCurK() && L.mode === 'biv' ? '<span class="sugnote">Suggested settings</span>' : '<button class="sugnote" data-k="sug">Suggested settings</button>';
}
const labCurK = () => `${S.lab.vein}|${S.lab.pole}|${S.lab.vv}`;
function bindLab() {
  $('#lab-vein').innerHTML = VEINS.map(([v, t]) => `<button data-v="${v}">${t}</button>`).join('');
  $('#lab-pole').innerHTML = POLES.map(([p]) => `<button data-v="${p}">${p}</button>`).join('');
  $('#lab-rv').innerHTML = RV_SITES.map(([v, t]) => `<button data-v="${v}">${t}</button>`).join('');
  const rerun = () => { S.lab.cur = null; runScenario(S.scen, { keepTimeline: true, fromPick: !!S.ectopic }); renderSaves(); };
  $('#lab-vein').onclick = e => { const b = e.target.closest('button'); if (!b) return; S.lab.vein = b.dataset.v; if (S.lab.mode === 'off') S.lab.mode = 'biv'; rerun(); };
  $('#lab-pole').onclick = e => { const b = e.target.closest('button'); if (!b) return; S.lab.pole = b.dataset.v; if (S.lab.mode === 'off') S.lab.mode = 'biv'; rerun(); };
  $('#lab-rv').onclick = e => { const b = e.target.closest('button'); if (!b) return; S.lab.rv = b.dataset.v; if (S.lab.mode === 'off' || S.lab.mode === 'lv') S.lab.mode = 'biv'; rerun(); };
  $('#lab-mode').onclick = e => { const b = e.target.closest('button'); if (!b) return; S.lab.mode = b.dataset.v; rerun(); };
  $('#lab-ra').onclick = e => { const b = e.target.closest('button'); if (!b) return; S.lab.ra = b.dataset.v === 'on'; if (S.lab.mode === 'off') S.lab.mode = 'biv'; rerun(); };
  $('#lab-lat').onclick = e => { const b = e.target.closest('button'); if (!b) return; S.lab.lat = +b.dataset.v; rerun(); };
  let tm = 0; const live = (id, k) => $(id).addEventListener('input', e => { S.lab[k] = +e.target.value; syncLabUI(); clearTimeout(tm); tm = setTimeout(rerun, 120); });
  live('#lab-av', 'av'); live('#lab-vv', 'vv');
  $('#lab-save').onclick = labQuickSave;
  $('#lab-saves').onclick = e => { const g = e.target.closest('.go'), d = e.target.closest('.del');
    if (d) { const n = +d.dataset.n; savesWrite(savesRead().filter(x => x.n !== n)); if (S.lab.cur === n) S.lab.cur = null; renderSaves(); }
    else if (g) labRestore(+g.dataset.n); };
  renderSaves();
  $('#lab-sug').onclick = e => { const b = e.target.closest('button[data-k]'); if (!b || !S.lab.sugK) return; const [v, p, vv] = S.lab.sugK.split('|'); Object.assign(S.lab, { vein: v, pole: p, mode: 'biv', vv: +vv || 0 }); rerun(); };
}
function labOpen(on) {
  S.lab.open = on; $('#lab').hidden = !on; $('#lab-btn').setAttribute('aria-pressed', on); syncTopr();
  // on: pacing starts (the last setting, else BiV) with the conduction map; off: pacing stops and the plain wave returns
  const rerun = () => runScenario(S.scen, { keepTimeline: true, fromPick: !!S.ectopic });
  // like Curves, Lead Lab opens with the conduction system and Purkinje fibres hidden (the boxes stay usable); closing restores them
  const vis = v => { $('#t-cs').checked = S.showCS = v[0]; $('#t-purk').checked = S.showPurk = v[1]; };
  if (on) { S.lab.vis = [S.showCS !== false, S.showPurk !== false]; vis([false, false]); }
  else if (S.lab.vis) { vis(S.lab.vis); S.lab.vis = null; }
  if (on) { if (S.lab.mode === 'off') { S.lab.mode = S.lab.last || 'biv'; rerun(); } else labUpdate(); setMode('cond'); }
  else { if (S.lab.mode !== 'off') { S.lab.last = S.lab.mode; S.lab.mode = 'off'; rerun(); } setMode('wave'); labUpdate(); }
}
// quick saves: a snapshot of the rhythm, every lead setting and the resulting metrics, kept in this browser for later review
const SAVE_KEY = 'conductionsim.leadlab.saves';
function savesRead() { try { return JSON.parse(localStorage.getItem(SAVE_KEY) || '[]'); } catch (e) { return S.lab.mem || []; } }
function savesWrite(a) { S.lab.mem = a; try { localStorage.setItem(SAVE_KEY, JSON.stringify(a)); } catch (e) { } }
const MODE_TXT = { off: 'Off', rv: 'RV only', lv: 'LV only', biv: 'BiV' };
const RV_NAME = Object.fromEntries(RV_SITES.map(r => [r[0], r[1]]));
function labQuickSave() {
  const L = S.lab, m = actMetrics(S.sim.at), src = $('#sel-demo').value, rhythm = $('#pick-name').textContent;
  const a = savesRead(); const n = (a.reduce((x, r) => Math.max(x, r.n || 0), 0)) + 1;
  a.unshift({ n, t: Date.now(), src, rhythm, vein: L.vein, pole: L.pole, rv: L.rv, mode: L.mode, ra: !!L.ra, av: L.av, vv: L.vv, lat: L.lat || 0, qrs: Math.round(m.qrs), lag: Math.round(Math.abs(m.lag)), lvat: Math.round(m.lvat) });
  savesWrite(a.slice(0, 50)); S.lab.cur = n; renderSaves(); setStatus(`Saved as #${n}.`);
}
function renderSaves() {
  const box = $('#lab-saves'); if (!box) return; const a = savesRead();
  const when = t => { const d = new Date(t); return d.toLocaleDateString(undefined, { month: 'short', day: 'numeric' }) + ' ' + d.toLocaleTimeString(undefined, { hour: 'numeric', minute: '2-digit' }); };
  box.innerHTML = a.map(r => `<div class="sv${r.n === S.lab.cur ? ' on' : ''}"><button class="go" data-n="${r.n}" title="Restore these settings"><b>#${r.n}</b> ${esc(r.rhythm)}<br>`
    + `${r.mode === 'rv' ? '' : esc(VNAME[r.vein] || r.vein) + ' ' + r.pole + ' · '}${r.mode === 'lv' ? '' : 'RV ' + esc((RV_NAME[r.rv] || r.rv).toLowerCase()) + ' · '}${MODE_TXT[r.mode]}${r.ra ? ' · AV ' + r.av : ''}${r.mode === 'biv' ? ' · VV ' + r.vv : ''}<br>`
    + `<span class="q">QRS ${r.qrs} · LV lat–sep ${r.lag} · LVAT ${r.lvat} ms · ${when(r.t)}</span></button><button class="del" data-n="${r.n}" aria-label="Delete save ${r.n}" title="Delete">✕</button></div>`).join('');
}
async function labRestore(n) {
  const r = savesRead().find(x => x.n === n); if (!r) return;
  // the stored rhythm comes back first (a stored example or a modeled rhythm); an uploaded EKG cannot be reloaded, so its settings go on the EKG that is open
  if (r.src && r.src !== $('#sel-demo').value) {
    $('#sel-demo').value = r.src;
    if (r.src.startsWith('sample:')) await loadSample(r.src.slice(7), $('#sel-demo').selectedOptions[0].textContent); else loadDemo(r.src);
    syncPick();
  } else if (!r.src) setStatus(`#${r.n} was made on an uploaded EKG; its settings are applied to the EKG now open.`);
  Object.assign(S.lab, { vein: VNAME[r.vein] ? r.vein : 'lat', pole: r.pole, rv: RV_SITES.some(q => q[0] === r.rv) ? r.rv : 'lsep', mode: r.mode, ra: !!r.ra, av: r.av, vv: r.vv, lat: r.lat || 0, cur: r.n });
  runScenario(S.scen, { keepTimeline: true, fromPick: !!S.ectopic }); renderSaves();
}
// three suggested placements for the loaded rhythm: every vein x pole, biventricular and LV-only, scored by total
// ventricular activation time on the activation field alone (no forward EKG); the best pole of the three best veins
async function labSuggest() {
  // Three placements that best resynchronise the loaded rhythm. CRT aims to bring the LV lateral wall level with
  // the septum (intraventricular) and the LV level with the RV (interventricular), and to narrow the QRS (Kim, CRT ECG
  // review; van Stipdonk et al. 2015). Scored on the activation field alone (no forward EKG): |LV lateral - septal| +
  // |LV - RV| mean activation, plus half the total ventricular activation time. Each free-wall vein x electrode with the
  // set LV latency; then, as in VV optimisation, the best ten again with LV or RV pre-excitation of 20 and 40 ms. The
  // best setting in each of the three veins is offered.
  const key = JSON.stringify([S.scen, S.lab.av, S.lab.rv, S.lab.lat, labTracks()]); if (S.lab.sugKey === key) return; S.lab.sugKey = key;
  const box = $('#lab-sug'); box.innerHTML = '<span class="sugnote">…</span>';
  const trk = labTracks(), e00 = toEngine(S.scen), e0 = trk ? trackedEngine(S.scen, e00).e : e00;
  if (S.lab.rv === 'lbbap') e0.blocks = Object.assign({}, e0.blocks, { LBB: 1 });   // no retrograde conduction up the left bundle (as in runScenario)
  const tV = trk ? atrialSense(e0) + S.lab.av : 0, g = labGeo(), intr = trk ? intrinsicSources(e0) : [], res = [], lat = S.lab.lat || 0;
  const actOnly = pace => { const p = HE.baseParams(S.H, e0); if (!trk || ['focal', 'vt', 'chb'].includes(e0.rhythm)) p.cv[S.H.CL.AVN] = 0; p.sources = (intr || []).concat(pace); return HE.solve(S.H, p); };
  const score = (v, pl, m, vv) => { const lv = g.nodes[v][pl], pace = m === 'biv' ? [...rvSources(g, S.lab.rv, tV + Math.max(0, vv)), [lv, tV + Math.max(0, -vv) + lat]] : [[lv, tV + lat]];
    const a = actMetrics(actOnly(pace)); return { v, pl, m, vv, q: a.qrs, lag: a.lag, inter: a.inter, s: Math.abs(a.lag) + Math.abs(a.inter) + 0.5 * a.qrs }; };
  let n = 0;
  // BiV only: without an atrial lead there is no intrinsic conduction for LV-only pacing to fuse with
  for (const [v] of VEINS) for (const [pl] of POLES) for (const m of ['biv']) {
    res.push(score(v, pl, m, 0)); if (++n % 8 === 0) { await yieldUI(); if (S.lab.sugKey !== key) return; } }
  const top = res.filter(r => r.m === 'biv').sort((a, b) => a.s - b.s).slice(0, 10);
  for (const t of top) for (const vv of [-40, -20, 20, 40]) { res.push(score(t.v, t.pl, 'biv', vv)); if (++n % 8 === 0) { await yieldUI(); if (S.lab.sugKey !== key) return; } }
  res.sort((a, b) => a.s - b.s); const pick = [], seen = new Set(); for (const r of res) { if (seen.has(r.v)) continue; seen.add(r.v); pick.push(r); if (pick.length === 3) break; }
  // the default is the best setting in the lateral vein; it replaces the lead settings only while they are still the
  // previous suggestion (or none was made yet), so a setting chosen by hand stays
  const sug = res.find(r => r.v === 'lat') || res[0], prev = S.lab.sugK;
  S.lab.sug = [sug]; S.lab.sugAll = res; S.lab.sugK = `${sug.v}|${sug.pl}|${sug.vv}`;
  if (!prev || prev === labCurK()) { Object.assign(S.lab, { vein: sug.v, pole: sug.pl, vv: sug.vv }); if (S.lab.mode !== 'off') S.lab.mode = 'biv'; S.lab.cur = null;
    runScenario(S.scen, { keepTimeline: true, fromPick: !!S.ectopic }); renderSaves(); }
  syncLabUI();
}

// ================================================================ Frank and other orthogonal curves
// Frank X, Y, Z from the 12 leads (Kors regression, vcgmath.js), and the Valdés pairs: two leads whose axes are
// perpendicular in the idealised lead geometry, drawn as A(t)·u_A + B(t)·u_B (Bermejo Valdés 2026). Recorded median
// beat (grey) and model beat (yellow), on one time base (ms from QRS onset), in panels and inside the heart.
const VM = window.VCGMath, D2R = Math.PI / 180;
const cvFr = a => [Math.cos(a * D2R), Math.sin(a * D2R), 0], cvPr = a => [Math.cos(a * D2R), 0, Math.sin(a * D2R)];
const CV_U = { I: cvFr(0), II: cvFr(60), III: cvFr(120), aVR: cvFr(-150), aVL: cvFr(-30), aVF: cvFr(90), V1: cvPr(120), V2: cvPr(90), V3: cvPr(75), V4: cvPr(60), V5: cvPr(30), V6: cvPr(0) };
const CV_PAIRS = [['I', 'II'], ['I', 'aVF'], ['II', 'aVL'], ['III', 'aVR'], ['V1', 'V5'], ['V2', 'V6'], null, ['aVF', 'V1'], ['aVF', 'V2'], ['aVF', 'V3'], ['aVF', 'V4'], ['aVF', 'V5'], ['aVF', 'V6'], null, ['V2', 'I'], ['V2', 'II'], ['V2', 'III'], ['V2', 'aVR'], ['V2', 'aVL'], ['V2', 'aVF']];
S.cv = { open: false, sel: ['I|II'], win: { P: false, QRS: true, T: true }, inHeart: true, data: null, stretch: false, toroid: false };
// both beats sampled every 2 ms from before P to after T, baseline (PR segment) removed
function cvBuild() {
  const sim = S.sim; if (!sim) { S.cv.data = null; return; }
  const m = S.meas && S.meas.ok ? S.meas : null, lag = m ? (S.fitLag || 0) : 0, v0 = Math.round(sim.vmin);
  const qrs = m ? m.qrs : sim.vmax - sim.vmin, pr = m ? m.pr : (sim.amin != null && !sim.dissociated ? sim.vmin - sim.amin : null);
  const qt = m && m.qt > qrs + 80 ? m.qt : sim.rmax - sim.vmin + 20, k0 = -Math.round(pr ? pr + 20 : 60), k1 = Math.round(qt + 40), st = 2;
  const ks = []; for (let k = k0; k <= k1; k += st) ks.push(k);
  const base = (arr) => { let s = 0, c = 0; ks.forEach((k, j) => { if (k >= -25 && k <= -8) { s += arr[j]; c++; } }); const b = c ? s / c : 0; return arr.map(v => v - b); };
  const mod = {}, rec = m ? {} : null;
  for (const l of LEADS) { const L = sim.ecg.leads[l], g = (S.leadGain && S.leadGain[l]) || S.cmpGain || 1, cs = (m && S.colShift && S.colShift[COL_OF[l]]) || 0; mod[l] = base(ks.map(k => (L[v0 + k + lag] || 0) * g));
    // separately recorded columns: each column of the recording is moved onto the model's time base, so all 12 leads line up
    if (rec && m.med[l]) { const s2 = m.med[l].sig; rec[l] = base(ks.map(k => { const x = m.on + (k - cs) * m.fs / 1000, i = Math.floor(x), f = x - i; return (s2[i] ?? 0) * (1 - f) + (s2[i + 1] ?? s2[i] ?? 0) * f; })); } }
  if (rec && VM && VM.completeLimb(rec).length) for (const l in rec) delete rec[l];
  const seg = k => (pr && k >= -pr && k < -pr + 120 && k < -10) ? 'P' : (k >= -6 && k <= qrs + 6) ? 'QRS' : (k > qrs + 6 && k <= qt + 30) ? 'T' : null;
  const rr = m && m.rrMed ? m.rrMed : 60000 / Math.max(20, scenRate(S.scen) || 72);
  S.cv.data = { rr, ks, mod, rec: rec && rec.I ? rec : null, seg: ks.map(seg), v0, lag };
  cvGeom();
}
// the selection as a list of curves: Frank (one 3D loop), one lead pair, or a whole group of pairs
const CV_GROUPS = { aVF: ['V1', 'V2', 'V3', 'V4', 'V5', 'V6'].map(v => ['aVF', v]), V2: ['I', 'II', 'III', 'aVR', 'aVL', 'aVF'].map(v => ['V2', v]) };
function cvItems() {
  const out = [], seen = new Set(), add = pr => { const k = pr.join('|'); if (!seen.has(k)) { seen.add(k); out.push({ name: pr.join(' × '), pair: pr }); } };
  for (const s of S.cv.sel) { if (s === 'frank') out.unshift({ name: "Frank's" }); else if (s.startsWith('g:')) CV_GROUPS[s.slice(2)].forEach(add); else add(s.split('|')); }
  return out;
}
// 3D points of one curve for one source: x left, y inferior, z anterior (mV)
function cvPoints(L, it) {
  if (!L) return null; const n = S.cv.data.ks.length;
  if (!it.pair) { const X = VM.toXYZ(Object.fromEntries(Object.entries(L).map(([k, v]) => [k, Float64Array.from(v)]))); return Array.from({ length: n }, (_, i) => [X.x[i], X.y[i], X.z[i]]); }
  // a pair is kept as its two lead values [A, B, 0]: the panel plots them on square axes (Valdés), the heart lays them
  // along the leads' real directions; this works for any two leads, perpendicular or not (I x II meet at ~60°)
  const [A, B] = it.pair, a = L[A], b = L[B]; if (!a || !b) return null;
  return Array.from({ length: n }, (_, i) => [a[i], b[i], 0]);
}
function cvGeom() {
  const D = S.cv.data; if (!D) return;
  // an uploaded or sample EKG shows its own (recorded) curves; a modeled rhythm, which has no recording, shows the model's
  D.items = cvItems().map(it => Object.assign(it, { pm: D.rec ? null : cvPoints(D.mod, it), pr: D.rec ? cvPoints(D.rec, it) : null }));
  // one scale for the whole beat, set by the QRS and ST-T whichever windows are shown, so the P loop keeps its true size
  let mx = 0.2; for (const it of D.items) for (const P of [it.pm, it.pr]) if (P) P.forEach((p, i) => { if (D.seg[i] === 'QRS' || D.seg[i] === 'T') mx = Math.max(mx, Math.hypot(p[0], p[1], p[2])); });
  D.mx = mx; cvTau(D); cvHeartGeom(); cvDraw(); drawCompare();
}
function cvIndex() { const D = S.cv.data; if (!D || !isFinite(S.tv)) return -1; const k = S.tv - D.v0 - D.lag, i = Math.round((k - D.ks[0]) / 2); return i >= 0 && i < D.ks.length ? i : -1; }
// panels: Frank in the frontal, horizontal and sagittal planes; each lead pair in its own plane (A across, B up)
const CV_PLANES = { F: ['Frontal', p => [p[0], p[1]]], H: ['Horizontal', p => [p[0], -p[2]]], S: ['Sagittal', p => [p[2], p[1]]] };
function cvPanels() {
  const box = $('#cv-plots'), items = cvItems(), n = items.reduce((a, it) => a + (it.pair ? 1 : 3), 0);
  if (!items.length) { box.className = 'none'; box.innerHTML = '<p class="cv-empty">No curves selected.</p>'; cvDraw(); return; }
  box.className = n === 1 ? 'one' : items.length === 1 && !items[0].pair ? '' : 'multi';
  box.innerHTML = items.map((it, i) => it.pair ? `<figure><canvas data-k="P" data-i="${i}"></canvas><figcaption>${it.name}</figcaption></figure>`
    : ['F', 'H', 'S'].map(k => `<figure><canvas data-k="${k}" data-i="${i}"></canvas><figcaption>${items.length > 1 ? "Frank's " + CV_PLANES[k][0].toLowerCase() : CV_PLANES[k][0]}</figcaption></figure>`).join('')).join('');
  cvDraw();
}
// the time axis under the plots: ms from QRS onset, the P, QRS and T windows, and where the beat is now
function cvTime(D, cur, dpr) {
  const cn = $('#cv-time'); if (!cn) return; const W = cn.clientWidth, H = cn.clientHeight; if (!W) return;
  if (cn.width !== Math.round(W * dpr)) { cn.width = Math.round(W * dpr); cn.height = Math.round(H * dpr); }
  const x = cn.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0); x.clearRect(0, 0, W, H);
  const k0 = D.ks[0], k1 = D.ks[D.ks.length - 1], pad = 8, X = k => pad + (k - k0) / (k1 - k0) * (W - pad - 24), yb = 15;
  const col = { P: CV_P.c, QRS: D.rec ? (LT ? '216,27,132' : '240,80,165') : (LT ? '106,18,80' : '249,145,204'), T: CV_J.c };   // the same colours as the P, QRS and ST-T parts of the loops
  for (const w of ['P', 'QRS', 'T']) { let a = null, b = null; D.seg.forEach((g, i) => { if (g === w) { if (a == null) a = D.ks[i]; b = D.ks[i]; } }); if (a == null) continue;
    const on = S.cv.win[w]; x.fillStyle = `rgba(${col[w]},${on ? .28 : .08})`; x.fillRect(X(a), yb - 9, X(b) - X(a), 9);
    x.fillStyle = on ? `rgb(${col[w]})` : (LT ? 'rgba(106,18,80,.3)' : 'rgba(255,255,255,.3)'); x.font = '600 9px system-ui,sans-serif'; x.textAlign = 'center'; x.fillText(w, (X(a) + X(b)) / 2, yb - 11.5 < 8 ? yb - 2 : yb - 11); }
  x.strokeStyle = (LT ? 'rgba(106,18,80,.35)' : 'rgba(255,255,255,.35)'); x.lineWidth = 1; x.beginPath(); x.moveTo(X(k0), yb + .5); x.lineTo(X(k1), yb + .5); x.stroke();
  x.fillStyle = (LT ? '#963878' : '#d9a9cf'); x.font = '9.5px system-ui,sans-serif'; x.textAlign = 'center';
  for (let k = Math.ceil(k0 / 20) * 20; k <= k1; k += 20) { const big = k % 100 === 0; x.strokeStyle = big ? (LT ? 'rgba(106,18,80,.5)' : 'rgba(255,255,255,.5)') : (LT ? 'rgba(106,18,80,.22)' : 'rgba(255,255,255,.22)'); x.beginPath(); x.moveTo(X(k) + .5, yb); x.lineTo(X(k) + .5, yb + (big ? 5 : 3)); x.stroke(); if (big) x.fillText(k, X(k), yb + 15); }
  x.textAlign = 'left'; x.fillText('ms', W - 15, yb + 3.5);
  if (cur >= 0) { const c = X(D.ks[cur]); x.strokeStyle = (LT ? '#6a1250' : '#fff0f8'); x.lineWidth = 1.5; x.beginPath(); x.moveTo(c, 3); x.lineTo(c, yb + 4); x.stroke(); x.fillStyle = (LT ? '#6a1250' : '#fff0f8'); x.beginPath(); x.arc(c, yb, 2.6, 0, 7); x.fill(); }
}
function cvDraw() {
  if (!S.cv.open) return; const D = S.cv.data; if (!D || !D.items) return;
  const cur = cvIndex(), dpr = Math.min(2, devicePixelRatio || 1);
  cvTime(D, cur, dpr);
  document.querySelectorAll('#cv-plots canvas').forEach(cn => {
    const k = cn.dataset.k, it = D.items[+cn.dataset.i], W = cn.clientWidth, H = cn.clientHeight; if (!W || !it || !(it.pm || it.pr) || (!it.pair && !CV_PLANES[k])) return;
    if (cn.width !== Math.round(W * dpr)) { cn.width = Math.round(W * dpr); cn.height = Math.round(H * dpr); }
    const x = cn.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0); x.clearRect(0, 0, W, H);
    const an = it.pair && cvAnatPanel(it.pair), proj = !it.pair ? CV_PLANES[k][1] : an ? p => [p[0] * an.a[0] + p[1] * an.b[0], p[0] * an.a[1] + p[1] * an.b[1]] : p => [p[0], -p[1]];
    const sc = Math.min(W, H) * 0.44 / D.mx, cx = W / 2, cy = H / 2;
    x.strokeStyle = (LT ? 'rgba(106,18,80,.1)' : 'rgba(255,255,255,.08)'); x.beginPath();
    if (an) { // the two lead axes at their true angles in this plane, each named at its positive end
      const R = Math.hypot(W, H); for (const d of [an.a, an.b]) { x.moveTo(cx - d[0] * R, cy - d[1] * R); x.lineTo(cx + d[0] * R, cy + d[1] * R); } x.stroke();
      x.fillStyle = (LT ? 'rgba(106,18,80,.4)' : 'rgba(255,255,255,.32)'); x.font = '9px system-ui,sans-serif'; x.textAlign = 'center'; x.textBaseline = 'middle';
      const r = Math.min(W, H) * 0.46; [[an.a, it.pair[0]], [an.b, it.pair[1]]].forEach(([d, t]) => x.fillText(t, Math.max(10, Math.min(W - 10, cx + d[0] * r)), Math.max(8, Math.min(H - 8, cy + d[1] * r))));
    } else { x.moveTo(0, cy); x.lineTo(W, cy); x.moveTo(cx, 0); x.lineTo(cx, H); x.stroke(); }
    // from the J point on (ST segment and T wave) the curve turns amber
    const line = (P, col, colJ, lw) => { x.lineWidth = lw; x.lineJoin = 'round'; let last = null, cc = null;
      P.forEach((p, i) => { const s = D.seg[i]; if (!s || !S.cv.win[s]) { if (cc) x.stroke(); last = null; cc = null; return; }
        const [u, v] = proj(p), X = cx + u * sc, Y = cy + v * sc, c = s === 'T' ? colJ : s === 'P' ? CV_P.css : col;
        if (c !== cc) { if (cc) x.stroke(); x.strokeStyle = c; x.beginPath(); last ? x.moveTo(last[0], last[1]) : x.moveTo(X, Y); cc = c; }
        x.lineTo(X, Y); last = [X, Y]; }); if (cc) x.stroke(); };
    if (it.pr) line(it.pr, (LT ? 'rgba(216,27,132,.85)' : 'rgba(240,80,165,.9)'), CV_J.css, 2.2);
    if (it.pm) line(it.pm, (LT ? '#6a1250' : '#f991cc'), CV_J.cssM, 1.3);
    // time marks every 10 ms along the model loop (the beat runs from one mark to the next)
    const dotC = it.pr ? (LT ? 'rgba(170,20,110,.9)' : 'rgba(226,225,185,.9)') : (LT ? 'rgba(106,18,80,.85)' : 'rgba(249,145,204,.85)'); (it.pr || it.pm).forEach((p, i) => { const s = D.seg[i]; if (!s || !S.cv.win[s] || D.ks[i] % 10) return; x.fillStyle = s === 'T' ? CV_J.css : s === 'P' ? CV_P.css : dotC; const [u, v] = proj(p); x.beginPath(); x.arc(cx + u * sc, cy + v * sc, D.ks[i] % 50 ? 1 : 1.8, 0, 7); x.fill(); });
    if (cur >= 0 && D.seg[cur] && S.cv.win[D.seg[cur]]) for (const [P, col] of [[it.pr, (LT ? '#d81b84' : '#e2e1b9')], [it.pm, (LT ? '#6a1250' : '#fff0f8')]]) { if (!P) continue; const [u, v] = proj(P[cur]);
      x.strokeStyle = col; x.lineWidth = 1; x.beginPath(); x.moveTo(cx, cy); x.lineTo(cx + u * sc, cy + v * sc); x.stroke(); x.fillStyle = col; x.beginPath(); x.arc(cx + u * sc, cy + v * sc, 2.6, 0, 7); x.fill(); }
  });
}
// inside the heart: the loops centred on the ventricles (58 mm for the largest vector) and the moving heart vector(s)
function cvToWorld(p) { const C = S.H.Cv, s = 58 / S.cv.data.mx; return [C[0] + p[0] * s, C[1] - p[1] * s, C[2] + p[2] * s]; }
// Curves selection colours: lead A and lead B of a pair (same tints on the 12-lead and on the 3D axes), the time-
// unrolled Valdés curve, and the grid box
const CV_COL = LT ? { a: [0.59, 0.22, 0.47], b: [0.59, 0.22, 0.47], t: [0.42, 0.07, 0.31], aCss: 'rgba(150,56,120,.17)', bCss: 'rgba(150,56,120,.17)', aTx: '#963878', bTx: '#963878', grid: [0.42, 0.07, 0.31, 0.2] }
  : { a: [0.886, 0.882, 0.725], b: [0.886, 0.882, 0.725], t: [1, 0.94, 0.97], aCss: 'rgba(226,225,185,.17)', bCss: 'rgba(226,225,185,.17)', aTx: '#e2e1b9', bTx: '#e2e1b9', grid: [0.886, 0.686, 0.87, 0.24] };   // one highlight colour (Pistachio / G72) for the selected leads, unused by the loops
// ST-T (J point onward) on the curves: amber, apart from the teal of the QRS
const CV_J = LT ? { rgb: [0.8, 0.5, 0.1], css: 'rgba(204,128,26,.9)', cssM: '#a8650f', c: '204,128,26' } : { rgb: [0.95, 0.66, 0.28], css: 'rgba(242,168,72,.9)', cssM: '#f6c27a', c: '242,168,72' };
// P wave on the curves: Solarized grey (base0 / base1), the colour of P on the time axis
const CV_P = LT ? { rgb: [0.56, 0.47, 0.53], css: 'rgba(143,120,135,.95)', c: '143,120,135' } : { rgb: [0.827, 0.761, 0.808], css: 'rgba(211,194,206,.9)', c: '211,194,206' };
// which leads the selected curves are built from: lead -> 'a' | 'b' (a single pair) or 'ab' (several); Frank's uses none
function cvHiLeads() {
  const D = S.cv.data; if (!S.cv.open || !D || !D.items) return {};
  const pairs = D.items.filter(it => it.pair), out = {};
  if (pairs.length === 1 && D.items.length === 1) { out[pairs[0].pair[0]] = 'a'; out[pairs[0].pair[1]] = 'b'; }
  else for (const it of pairs) for (const l of it.pair) out[l] = 'ab';
  return out;
}
// Curves in the heart: centred on Wilson's central terminal (mean of the RA, LA and LL electrodes) and laid along each
// lead's direction as the body electrodes give it (limb leads between the limb electrodes, V1-V6 from WCT to the chest
// electrode). The panels keep Valdés' idealised perpendicular axes; inside the heart the true angle between the leads shows.
function cvWCT() { const e = S.H.electrodes; return [0, 1, 2].map(c => (e.RA[c] + e.LA[c] + e.LL[c]) / 3); }
function cvLeadDir(l) {   // unit lead direction in world mm (x anatomic left, y cephalad, z anterior)
  const e = S.H.electrodes, m = (p, q) => [0, 1, 2].map(c => (p[c] + q[c]) / 2), W = cvWCT();
  const d = { I: sub(e.LA, e.RA), II: sub(e.LL, e.RA), III: sub(e.LL, e.LA), aVR: sub(e.RA, m(e.LA, e.LL)), aVL: sub(e.LA, m(e.RA, e.LL)), aVF: sub(e.LL, m(e.RA, e.LA)) }[l] || (e[l] ? sub(e[l], W) : [1, 0, 0]);
  return norm(d);
}
// V2-group panels drawn anatomically: each panel is the plane of V2 and a limb lead, turned within that plane so the
// limb lead lies at its own frontal-plane (hexaxial) angle - I to the right, II 60° and III 120° below it, aVF down,
// aVL 30° up, aVR 150° - and V2 at its true angle from that lead. Each lead's value runs along its own axis, so the loop sits at its anatomical angle. Returns the two screen
// unit vectors (x right, y down).
function cvAnatPanel(pair) {
  if (pair[0] !== 'V2' || !CV_GROUPS.V2.some(q => q[1] === pair[1]) || !S.H) return null;
  const key = pair.join('|'); (S.cv.anat = S.cv.anat || {}); if (S.cv.anat[key]) return S.cv.anat[key];
  const dA = cvLeadDir(pair[0]), dB = cvLeadDir(pair[1]);
  const phi = Math.atan2(-dB[1], dB[0]), th = Math.acos(Math.max(-1, Math.min(1, dot(dA, dB))));   // limb lead in the frontal plane (y down); V2-limb angle
  // every plane is seen from the same side (from below and the patient's right, as Frank's horizontal plane is seen from
  // below and his sagittal plane from the right), so no panel is a mirror image: that fixes which way V2 turns from the lead
  const n = cross(dA, dB), v = (n[0] + n[1]) > 0 ? phi - th : phi + th;
  return (S.cv.anat[key] = { a: [Math.cos(v), Math.sin(v)], b: [Math.cos(phi), Math.sin(phi)] });
}
function cvPairFrame() {
  const D = S.cv.data; G.pf = null; if (!D || !D.items || !S.H) return;
  G.pf = { O: cvWCT(), s: 58 / D.mx, dir: {} };
  for (const it of D.items) if (it.pair) for (const l of it.pair) G.pf.dir[l] = cvLeadDir(l);
}
// time axis of the curves in the heart (Nonplanar): from Wilson's central terminal to the apex. Each window (P, QRS, ST-T)
// runs its full length, so the QRS ends at the apex and the ST-T starts again at the terminal (each has its own time scale).
// The P wave runs on the same line before the terminal, on the ST-T's (slower) time scale, and ends at the terminal: it
// starts back along the line beyond WCT, about a third of the axis length toward the base (short of the SA node)
function cvTau(D) { const f = {}, l = {}; D.seg.forEach((g, i) => { if (g) { if (f[g] == null) f[g] = i; l[g] = i; } });
  const qn = f.T != null ? Math.max(1, l.T - f.T) : f.QRS != null ? Math.max(1, (l.QRS - f.QRS) * 3.5) : 1;
  D.tau = D.seg.map((g, i) => !g ? 0 : g === 'P' ? -(l.P - i) / qn : (i - f[g]) / Math.max(1, l[g] - f[g])); }
function cvApex() { return S.H.A.apex.map(v => v * HE.K); }
// Toroid: a ring around the time axis (the line from the central terminal to the apex), centred halfway along it. One beat
// (RR) is one turn around the ring, starting at the front with the QRS onset. In the tube's cross-section lead A points away
// from the axis and lead B lies at its true (electrode-based) angle to it, on the side of the apex; so the tube radius is the size of the pair's
// vector, r(t), and the distance from the axis is R + r cos(theta). The ring radius R is fixed and larger than any r, so
// the hole stays open. All pairs share one scale. Frank's loop has three values and is not drawn here.
const TOR = { R: 42, r: 27 };
function cvTorus() {
  const D = S.cv.data, O = cvWCT(), ap = cvApex(), ax = norm(sub(ap, O)), f = [0, 0, 1], e1 = norm(sub(f, ax.map(v => v * dot(f, ax))));
  const T = { C: [0, 1, 2].map(c => (O[c] + ap[c]) / 2), ax, e1, e2: cross(ax, e1), O, ap, T0: Math.max(D.rr, D.ks[D.ks.length - 1] - D.ks[0]), s: 1 };
  let mx = 0.05; for (const it of D.items) if (it.pair) { const c = dot(cvLeadDir(it.pair[0]), cvLeadDir(it.pair[1])); it.tc = [c, Math.sqrt(Math.max(0, 1 - c * c))];
    (it.pr || it.pm || []).forEach((p, i) => { if (D.seg[i] === 'QRS' || D.seg[i] === 'T') mx = Math.max(mx, Math.hypot(...cvTorAB(p, it))); }); }
  T.s = TOR.r / mx; return T;
}
function cvTorAB(p, it) { return [p[0] + p[1] * it.tc[0], p[1] * it.tc[1]]; }   // the pair's vector in its own plane: along lead A, and across it
function cvTorPt(i, off, a, b) { const T = G.tor, h = S.cv.data.ks[i] / T.T0 * 2 * Math.PI + off, c = Math.cos(h), n = Math.sin(h), q = TOR.R + a * T.s;
  return [0, 1, 2].map(k => T.C[k] + q * (c * T.e1[k] + n * T.e2[k]) + b * T.s * T.ax[k]); }
// where a curve's vectors start: the central terminal, the time axis (Nonplanar) or the ring's centre line (Toroid)
function cvBase(i, it) { return S.cv.toroid && it && it.pair ? cvTorPt(i, 0, 0, 0) : cvAxisAt(i); }
function cvAxisAt(i) { const O = G.pf ? G.pf.O : S.H.Cv, P = cvApex(), q = S.cv.stretch ? (S.cv.data.tau[i] || 0) : 0; return [0, 1, 2].map(c => O[c] + (P[c] - O[c]) * q); }
function cvWt(p, it, i) { if (S.cv.toroid && it.pair) return cvTorPt(i, 0, ...cvTorAB(p, it)); const w = cvW(p, it), O = G.pf ? G.pf.O : S.H.Cv, a = cvAxisAt(i); return [0, 1, 2].map(c => w[c] + a[c] - O[c]); }
// curve point -> world. A pair: its two lead values (recovered on the idealised axes) laid along the electrode-based
// lead directions. Frank's: X left, Y down, Z front.
function cvW(p, it) { const f = G.pf; if (!f) return cvToWorld(p);
  if (it && it.pair) { const [A, B] = it.pair, a = p[0], b = p[1], wa = f.dir[A], wb = f.dir[B]; return [0, 1, 2].map(c => f.O[c] + f.s * (a * wa[c] + b * wb[c])); }
  return [f.O[0] + p[0] * f.s, f.O[1] - p[1] * f.s, f.O[2] + p[2] * f.s]; }
// grid cube around the heart: one curve, or several pairs that share their first lead (aVF group, V2 group, or any such
// selection). It is square to lead A (the lead B direction, or their mean, made perpendicular to it); Frank's uses X, Y, Z.
// All six faces are built once; each frame draws only the three on the far side from the camera, so it stays behind.
function cvCage() {
  const D = S.cv.data; G.cage = null; G.axLab = [];
  const lab = $('#labels'); (G.axEls || []).forEach(e => e && e.remove()); G.axEls = [];
  if (G.rib) { ribUpload(G.rib.axes, { p: [], n: [], c: [], k: [] }); ribUpload(G.rib.time, { p: [], n: [], c: [], k: [] }); }
  if (!D || !D.items || !D.items.length || !G.rib || !G.pf) return;
  if (S.cv.toroid) {   // the t axis through the ring, and the ring's centre line (r = 0)
    if (!D.items.some(x => x.pair)) return;
    const T = G.tor, A = { p: [], n: [], c: [], k: [] }, c = LT ? [0.42, 0.07, 0.31] : [1, 1, 1], L = 62, at = q => [0, 1, 2].map(k => T.C[k] + T.ax[k] * q), ring = [];
    tubeTris([at(-L), at(L)], [-1, -1], 0.3, c, A, 6, 0.3);
    for (let q = 0; q <= 96; q++) { const h = q / 96 * 2 * Math.PI; ring.push([0, 1, 2].map(k => T.C[k] + TOR.R * (Math.cos(h) * T.e1[k] + Math.sin(h) * T.e2[k]))); }
    tubeTris(ring, ring.map(() => -1), 0.2, c, A, 6, 0.22); ribUpload(G.rib.time, A);
    const d = document.createElement('div'); d.className = 'lab axlab'; d.textContent = 't'; d.style.cssText = `color:${LT ? '#6a1250' : '#fff'};opacity:.45;font-size:15px;font-style:italic;text-shadow:none`; lab.appendChild(d);
    G.axLab.push([at(-L - 5), 't', null]); G.axEls.push(d); return;
  }
  const it = D.items[0], f = G.pf, C0 = f.O, Lc = 62;
  const shared = D.items.every(x => x.pair && x.pair[0] === it.pair?.[0]);
  // the time axis when nonplanar: a faint line from the central terminal to the apex and a faint "t" (15 %)
  let addT = () => { const O = f.O, ap = cvApex(), tu = norm(sub(ap, O)), TA = { p: [], n: [], c: [], k: [] };
    const q0 = S.cv.win.P ? Math.min(0, ...D.tau) : 0, st = [0, 1, 2].map(c => O[c] + (ap[c] - O[c]) * q0);   // back to the P onset
    tubeTris([st, ap], [-1, -1], 0.3, LT ? [0.42, 0.07, 0.31] : [1, 1, 1], TA, 6, 0.15); ribUpload(G.rib.time, TA);
    const d = document.createElement('div'); d.className = 'lab axlab'; d.textContent = 't'; d.style.cssText = `color:${LT ? '#6a1250' : '#fff'};opacity:.15;font-size:15px;font-style:italic;text-shadow:none`; lab.appendChild(d);
    G.axLab.push([[0, 1, 2].map(c => st[c] - tu[c] * 5), 't', null]); G.axEls.push(d); };
  if (!S.cv.stretch) addT = () => {};
  if (D.items.length > 1 && !shared) { addT(); return; }   // several curves: a cube only when they share lead A
  let E, axes;   // axes: [direction, label] for the lead axes drawn as faint rods
  if (it.pair) { const wa = f.dir[it.pair[0]], bs = D.items.map(x => f.dir[x.pair[1]]), mb = norm([0, 1, 2].map(c => bs.reduce((s, v) => s + v[c], 0)));
    const e2 = norm(sub(mb, wa.map(v => v * dot(mb, wa)))); E = [wa, e2, norm(cross(wa, e2))];
    axes = [[wa, it.pair[0] + ' +'], ...D.items.map((x, k) => [bs[k], x.pair[1] + ' +'])]; }
  else { E = [[1, 0, 0], [0, -1, 0], [0, 0, 1]]; axes = [[E[0], 'X +'], [E[1], 'Y +'], [E[2], 'Z +']]; }
  const P = [], faces = [], at = (k, sg, i, u, j, v) => [0, 1, 2].map(c => C0[c] + sg * Lc * E[k][c] + u * E[i][c] + v * E[j][c]);
  for (let k = 0; k < 3; k++) for (const sg of [-1, 1]) {
    const i = (k + 1) % 3, j = (k + 2) % 3, st0 = P.length / 3, n = 6;
    for (let q = -n; q <= n; q++) { const u = q / n * Lc; P.push(...at(k, sg, i, u, j, -Lc), ...at(k, sg, i, u, j, Lc)); }
    for (let q = -n; q <= n; q++) { const v = q / n * Lc; P.push(...at(k, sg, i, -Lc, j, v), ...at(k, sg, i, Lc, j, v)); }
    faces.push({ k, sg, start: st0, count: P.length / 3 - st0 });
  }
  const b = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(P), gl.STATIC_DRAW);
  G.cage = { b, faces, E, C: C0 };
  // faint lead axes through WCT, labelled at their positive ends
  G.axLab = axes.map(([e, t]) => [[0, 1, 2].map(c => C0[c] + e[c] * (Lc + 8)), t, it.pair ? CV_COL.aTx : null]);
  G.axEls = G.axLab.map(([, t, col]) => { const d = document.createElement('div'); d.className = 'lab axlab'; d.textContent = t; if (col) d.style.color = col; d.style.opacity = '.3'; lab.appendChild(d); return d; });
  addT();
  const A = { p: [], n: [], c: [], k: [] }, col = it.pair ? CV_COL.a : CV_COL.grid.slice(0, 3);
  for (const [e] of axes) tubeTris([[0, 1, 2].map(c => C0[c] - e[c] * Lc), [0, 1, 2].map(c => C0[c] + e[c] * Lc)], [-1, -1], 0.22, col, A, 6, it.pair ? 0.16 : 0.22);
  ribUpload(G.rib.axes, A);
}
// tube along a polyline (parallel-transported rings), pushed as plain triangles
function tubeTris(pts, ks, r, col, out, sides, al) {   // al: fixed alpha (else dim until reached, as the loops)
  sides = sides || 8; if (pts.length < 2) return;
  const T = pts.map((p, i) => norm(sub(pts[Math.min(pts.length - 1, i + 1)], pts[Math.max(0, i - 1)])));
  let n0 = Math.abs(T[0][1]) < 0.9 ? [0, 1, 0] : [1, 0, 0]; n0 = norm(sub(n0, T[0].map(v => v * dot(n0, T[0]))));
  const rings = []; let nv = n0;
  for (let i = 0; i < pts.length; i++) { nv = norm(sub(nv, T[i].map(v => v * dot(nv, T[i])))); const bv = cross(T[i], nv), ring = [];
    for (let j = 0; j < sides; j++) { const a = j / sides * 2 * Math.PI, c = Math.cos(a), sn = Math.sin(a), d = [nv[0] * c + bv[0] * sn, nv[1] * c + bv[1] * sn, nv[2] * c + bv[2] * sn];
      ring.push([pts[i][0] + d[0] * r, pts[i][1] + d[1] * r, pts[i][2] + d[2] * r, d]); } rings.push(ring); }
  const v = (i, j) => { const q = rings[i][j % sides]; out.p.push(q[0], q[1], q[2]); out.n.push(...q[3]); out.c.push(...col); out.k.push(ks[i], al || 0); };
  for (let i = 0; i < pts.length - 1; i++) for (let j = 0; j < sides; j++) { v(i, j); v(i + 1, j); v(i, j + 1); v(i, j + 1); v(i + 1, j); v(i + 1, j + 1); }
}
function ribUpload(o, out) {
  if (!o.p) { o.p = gl.createBuffer(); o.n = gl.createBuffer(); o.c = gl.createBuffer(); o.k = gl.createBuffer(); }
  for (const key of ['p', 'n', 'c', 'k']) { gl.bindBuffer(gl.ARRAY_BUFFER, o[key]); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(out[key].length ? out[key] : [0, 0, 0]), gl.DYNAMIC_DRAW); }
  o.cnt = out.p.length / 3;
}
// the loops as tubes, plus the surface the heart vector sweeps (origin to loop), one per curve; built when the curves change
function cvHeartGeom() {
  if (!G.rib) G.rib = { tube: {}, fan: {}, arrow: {}, axes: {}, time: {} };
  const D = S.cv.data, T = { p: [], n: [], c: [], k: [] }, F = { p: [], n: [], c: [], k: [] };
  cvPairFrame();
  if (D && D.items) {
    const C = G.pf ? G.pf.O : S.H.Cv, many = D.items.length > 1, r = many ? 0.3 : 0.45, fa = many ? 0.1 : 0.3;
    if (S.cv.toroid) G.tor = cvTorus();
    for (const it of D.items) { const pts = it.pr || it.pm, col0 = it.pr ? PAL.teal : PAL.gold; if (!pts || (S.cv.toroid && !it.pair)) continue;
      let run = [], rk = [], col = col0;
      const flush = () => { if (run.length > 1) { tubeTris(run, rk, r, col, T);
        for (let q = 0; q < run.length - 1; q++) for (const tri of [[cvBase(rk[q], it), run[q], run[q + 1]], [cvBase(rk[q], it), run[q + 1], cvBase(rk[q + 1], it)]]) { const nn = norm(cross(sub(tri[1], tri[0]), sub(tri[2], tri[0])));
          for (const w of tri) { F.p.push(...w); F.n.push(...nn); F.c.push(...col); F.k.push(rk[q + 1], fa); } } }
        run = []; rk = []; };
      pts.forEach((p, i) => { const sg = D.seg[i]; if (!sg || !S.cv.win[sg]) { flush(); return; }
        const c = sg === 'T' ? CV_J.rgb : sg === 'P' ? CV_P.rgb : col0;
        if (S.cv.stretch) { if (i && D.seg[i - 1] !== sg) flush(); }   // nonplanar: a new window starts again at the terminal
        else if (c !== col && run.length) { const lp = run[run.length - 1], lk = rk[rk.length - 1]; flush(); run = [lp]; rk = [lk]; }   // J point: new colour, same line
        col = c; run.push(cvWt(p, it, i)); rk.push(i); }); flush(); }
    if (S.cv.toroid) cvTorField(D, T);
  }
  ribUpload(G.rib.tube, T); ribUpload(G.rib.fan, F); cvCage();
}
// the field: each pair's curve repeated at even steps around the ring, faint (the same beat started at other angles), so any
// slice through the ring shows that pair's planar loop. The more pairs, the fewer copies of each
function cvTorField(D, T) {
  const its = D.items.filter(it => it.pair && (it.pr || it.pm)); if (!its.length) return;
  const n = Math.max(3, Math.min(24, Math.round(36 / its.length)));
  for (const it of its) { const pts = it.pr || it.pm, col0 = it.pr ? PAL.teal : PAL.gold;
    for (let j = 1; j < n; j++) { const off = j / n * 2 * Math.PI; let run = [], seg = null;
      const flush = () => { if (run.length > 1) tubeTris(run, run.map(() => -1), 0.2, seg === 'T' ? CV_J.rgb : seg === 'P' ? CV_P.rgb : col0, T, 4, LT ? 0.5 : 0.42); };
      pts.forEach((p, i) => { const g = D.seg[i] && S.cv.win[D.seg[i]] ? D.seg[i] : null;
        if (g !== seg) { const q = g && seg ? cvTorPt(i, off, ...cvTorAB(p, it)) : null; if (q) run.push(q); flush(); run = []; seg = g; if (!g) return; } else if (!g || (g !== 'QRS' && i % 3)) return;
        run.push(cvTorPt(i, off, ...cvTorAB(p, it))); }); flush(); } }
}
// the heart vector now: a slim shaft and a cone from the centre of the ventricles to each curve's current point
function cvHeartFrame() {
  if (!G.rib) return; const D = S.cv.data, i = cvIndex(), A = { p: [], n: [], c: [], k: [] };
  if (D && D.items && i >= 0 && D.seg[i] && S.cv.win[D.seg[i]]) {
    const many = D.items.length > 1;
    for (const it of D.items) { const pts = it.pr || it.pm; if (!pts || (S.cv.toroid && !it.pair)) continue; const C = cvBase(i, it), w = cvWt(pts[i], it, i), L = Math.hypot(...sub(w, C)); if (L < 1.5) continue;
      const u = sub(w, C).map(v => v / L), hl = Math.min(L * 0.3, many ? 3.2 : 4.2), base = [w[0] - u[0] * hl, w[1] - u[1] * hl, w[2] - u[2] * hl], col = [0.97, 0.96, 0.92];
      tubeTris([C, base], [-1, -1], many ? 0.22 : 0.32, col, A, 8);
      // cone: rings shrinking from the base to the tip
      const rings = [0, 0.5, 1].map(f => [base[0] + u[0] * hl * f, base[1] + u[1] * hl * f, base[2] + u[2] * hl * f]);
      const out = { p: [], n: [], c: [], k: [] }; tubeTris(rings, [-1, -1, -1], 1, col, out, 10);
      const rr = (many ? 0.75 : 0.95);
      for (let q = 0; q < out.p.length; q += 3) { // scale ring radius by distance along the cone
        const vi = q / 3, ringIdx = Math.floor((vi % 60) / 6), along = [0, 1, 0, 0, 1, 1][vi % 6] + Math.floor(vi / 60), f = 1 - along / 2;
        const c0 = rings[along]; out.p[q] = c0[0] + (out.p[q] - c0[0]) * rr * f; out.p[q + 1] = c0[1] + (out.p[q + 1] - c0[1]) * rr * f; out.p[q + 2] = c0[2] + (out.p[q + 2] - c0[2]) * rr * f; }
      for (const key of ['p', 'n', 'c', 'k']) A[key].push(...out[key]); }
  }
  ribUpload(G.rib.arrow, A); G.rib.cur = i < 0 ? 1e9 : i;
}
function bindCurves() {
  // three columns: Frank's over the single pairs, then each group button over its own members
  const cvB = p => `<button data-s="${p[0]}|${p[1]}"${S.cv.sel.includes(p[0] + '|' + p[1]) ? ' class="on"' : ''}>${p[0]}×${p[1]}</button>`;
  const cvCols = [[]]; CV_PAIRS.forEach(p => p ? cvCols[cvCols.length - 1].push(p) : cvCols.push([]));
  const cvHead = [`<button data-s="frank" class="fr">Frank's</button>`, `<button data-s="g:aVF" class="gp">aVF group</button>`, `<button data-s="g:V2" class="gp">V2 group</button>`];
  $('#cv-sel').innerHTML = cvCols.map((c, k) => `<div class="cvcol">${cvHead[k]}${c.map(cvB).join('')}</div>`).join('');
  // every button toggles on its own, so any mix (or none) can be shown together
  $('#cv-sel').onclick = e => { const b = e.target.closest('button'); if (!b) return; const v = b.dataset.s, cur = S.cv.sel;
    S.cv.sel = cur.includes(v) ? cur.filter(x => x !== v) : cur.concat(v);
    // a group and its member pairs move together: choosing a group chooses all its pairs (clearing it clears them), and
    // the group stays on only while every one of its pairs is on
    const gk = g => CV_GROUPS[g].map(p => p.join('|'));
    if (v.startsWith('g:')) { const m = gk(v.slice(2)); S.cv.sel = S.cv.sel.includes(v) ? S.cv.sel.concat(m.filter(k => !S.cv.sel.includes(k))) : S.cv.sel.filter(k => !m.includes(k)); }
    for (const g of Object.keys(CV_GROUPS)) { const on = gk(g).every(k => S.cv.sel.includes(k)), has = S.cv.sel.includes('g:' + g);
      if (on && !has) S.cv.sel.push('g:' + g); else if (!on && has) S.cv.sel = S.cv.sel.filter(k => k !== 'g:' + g); }
    document.querySelectorAll('#cv-sel button').forEach(x => x.classList.toggle('on', S.cv.sel.includes(x.dataset.s))); cvGeom(); cvPanels(); };
  // Nonplanar and Toroid are two ways of laying the curves out in time: one at a time
  const lay = k => { S.cv.stretch = k === 'stretch' && !S.cv.stretch; S.cv.toroid = k === 'toroid' && !S.cv.toroid;
    for (const [id, on] of [['#cv-str', S.cv.stretch], ['#cv-tor', S.cv.toroid]]) { $(id).classList.toggle('on', on); $(id).setAttribute('aria-pressed', on); } cvGeom(); };
  $('#cv-str').onclick = () => lay('stretch'); $('#cv-tor').onclick = () => lay('toroid');
  $('#cv-none').onclick = () => { S.cv.sel = []; document.querySelectorAll('#cv-sel button').forEach(x => x.classList.remove('on')); cvGeom(); cvPanels(); };
  $('#cv-win').onclick = e => { const b = e.target.closest('button'); if (!b) return; const w = b.dataset.w; S.cv.win[w] = !S.cv.win[w]; if (!Object.values(S.cv.win).some(Boolean)) S.cv.win[w] = true; b.classList.toggle('on', S.cv.win[w]); cvGeom(); };
  // the curves are always drawn in the heart (S.cv.inHeart stays true)
}
// upright phones (the bottom-sheet layout) and phones held sideways (two columns); the same queries as the stylesheets
const PHONE = matchMedia('(max-width:820px) and (orientation:portrait),(max-width:820px) and (min-height:501px)');
const LAND = matchMedia('(orientation:landscape) and (max-height:500px)');
function minSheet(sheet, on) { sheet.classList.toggle('min', on); syncMinBtns(); if (!on && sheet.id === 'curves') cvDraw(); }
function syncMinBtns() { for (const id of ['waves', 'curves', 'lab']) { const sh = $('#' + id), b = sh.querySelector('.lab-h .ic'), m = sh.classList.contains('min');
  if (!PHONE.matches && m) sh.classList.remove('min');
  b.textContent = PHONE.matches ? (m ? '⌃' : '⌄') : '✕'; b.setAttribute('aria-label', PHONE.matches ? (m ? 'Expand' : 'Minimize') : 'Close'); } }
function syncTopr() { const m = curModule(); $('.topr').classList.toggle('row', !!m); document.body.classList.toggle('sheet', !!m); document.body.classList.toggle('sheet-side', m === 'lab' || m === 'curves'); }
function curModule() { return S.lab.open ? 'lab' : S.cv.open ? 'curves' : S.wvOpen ? 'waves' : null; }
// one module at a time: whatever is showing is turned off first (its display undone), then the new one, unless it was the same
function setModule(k) {
  const cur = curModule(), next = k === cur ? null : k;
  for (const id of ['waves', 'curves', 'lab']) $('#' + id).classList.remove('min'); syncMinBtns();
  if (cur === 'lab') labOpen(false); else if (cur === 'curves') cvOpen(false); else if (cur === 'waves') wvOpen(false);
  if (next === 'lab') labOpen(true); else if (next === 'curves') cvOpen(true); else if (next === 'waves') wvOpen(true);
  syncTopr();
}
// Waves: the map panel, opening on Activation (Activation and Repolarization offered); closing it puts the heart back to the plain wave
function wvOpen(on) { S.wvOpen = on; $('#waves').hidden = !on; $('#wv-btn').setAttribute('aria-pressed', on);
  if (on) setMode(S.mode === 'rep' ? 'rep' : 'act'); else if (S.mode !== 'wave') setMode('wave'); }
function cvOpen(on) {
  S.cv.open = on; $('#curves').hidden = !on; $('#cv-btn').setAttribute('aria-pressed', on); syncTopr();
  // Curves hides the conduction system and Purkinje fibres (the boxes stay usable); closing restores what was set before
  const vis = on => { $('#t-cs').checked = S.showCS = on[0]; $('#t-purk').checked = S.showPurk = on[1]; };
  if (on) { S.cv.vis = [S.showCS !== false, S.showPurk !== false]; vis([false, false]); if (S.mode !== 'wave') setMode('wave'); cvBuild(); cvPanels(); }
  else if (S.cv.vis) { vis(S.cv.vis); S.cv.vis = null; }
  if (!on) drawCompare();
}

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
    // the page opens on Normal sinus rhythm; only a reload for a light/dark switch keeps the EKG that was open
    else { let keep = false; try { keep = sessionStorage.getItem('conductionsim-keep') === '1'; sessionStorage.removeItem('conductionsim-keep'); } catch (e) {}
      if (!(keep && await restoreShared())) { $('#sel-demo').value = 'normal'; loadDemo('normal'); const o = window.EKGShare && EKGShare.read(); S.srcT = o ? o.t : 0; } }
    syncPlay(); syncPick(); setStatus('');
    setModule('waves');   // opens on Waves > Activation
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
