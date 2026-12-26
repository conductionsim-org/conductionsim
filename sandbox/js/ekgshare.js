// One EKG across all ConductionSim pages, for this browser tab (sessionStorage; cleared when the tab closes).
// 'conductionsim-src' says what is loaded: { kind: 'sample', name, label } | { kind: 'upload', name, img (JPEG data URL) }
// | { kind: 'demo', value }. Pages that read images restore from it; the Valdés page uses the median beats in
// 'conductionsim-ekg', which every page writes after reading an EKG.
(function (root) {
  'use strict';
  const KEY = 'conductionsim-src';
  function save(o) {
    o = Object.assign({ t: Date.now() }, o);
    try { sessionStorage.setItem(KEY, JSON.stringify(o)); }
    catch (e) { // an image too large for storage: keep the record without it, so other pages at least use the median beats
      try { const p = Object.assign({}, o); delete p.img; p.kind = 'demo'; sessionStorage.setItem(KEY, JSON.stringify(p)); } catch (e2) { /* storage unavailable */ } }
    return o.t;
  }
  function read() { try { const o = JSON.parse(sessionStorage.getItem(KEY) || 'null'); return o && typeof o === 'object' && o.kind ? o : null; } catch (e) { return null; } }
  function toJPEG(canvas) { // stored copy of an uploaded EKG: JPEG, at most 2400 px wide
    const sc = Math.min(1, 2400 / canvas.width), c = document.createElement('canvas'); c.width = Math.round(canvas.width * sc); c.height = Math.round(canvas.height * sc);
    const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height); x.drawImage(canvas, 0, 0, c.width, c.height); return c.toDataURL('image/jpeg', 0.9);
  }
  async function toCanvas(url) {
    const img = new Image(); img.src = url; await img.decode();
    const c = document.createElement('canvas'); c.width = img.naturalWidth; c.height = img.naturalHeight; c.getContext('2d').drawImage(img, 0, 0); return c;
  }
  root.EKGShare = { save, read, toJPEG, toCanvas };
})(this);
