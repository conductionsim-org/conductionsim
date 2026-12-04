// Rule-based interpretation of measured 12-lead features -> conduction scenario for the 3D model.
// Criteria follow the uploaded literature (Josephson & Callans 2005; Haqqani 2009; Sapp 2017;
// Sundar et al. LBBB review; Boulakia 2009; Kloosterman 2025).
(function (root) {
  'use strict';
  const SEGNAME = { 1: 'basal anterior', 2: 'basal anteroseptal', 3: 'basal inferoseptal', 4: 'basal inferior', 5: 'basal inferolateral', 6: 'basal anterolateral',
    7: 'mid anterior', 8: 'mid anteroseptal', 9: 'mid inferoseptal', 10: 'mid inferior', 11: 'mid inferolateral', 12: 'mid anterolateral',
    13: 'apical anterior', 14: 'apical septal', 15: 'apical inferior', 16: 'apical lateral', 17: 'apex',
    20: 'RV basal free wall / inflow', 21: 'RV mid free wall', 22: 'RV apex', 23: 'RV outflow tract (RVOT)', 30: 'right atrium', 31: 'left atrium', 32: 'interatrial septum' };

  const pos = v => v != null && v > 0, neg = v => v != null && v < 0;

  function interpret(m, opts) {
    opts = opts || {};
    const F = []; // findings {title, detail, ref}
    const ar = m.area || {}, amp = m.amp || {};
    const hr = m.hr, qrs = m.qrs, axis = m.axis;
    const wide = qrs >= 120;
    // irregularity: median successive RR difference
    let irr = 0;
    if (m.rr && m.rr.length > 3) { const d = []; for (let i = 1; i < m.rr.length; i++) d.push(Math.abs(m.rr[i] - m.rr[i - 1])); d.sort((a, b) => a - b); irr = d[d.length >> 1] / (m.rrMed || 1000); }
    const sc = { rhythm: 'sinus', hr: Math.round(hr), blocks: {}, notes: [] };
    F.push({ k: 'Rate', v: `${Math.round(hr)} bpm`, d: `median RR ${Math.round(m.rrMed || 0)} ms from ${m.nBeats} detected beats` });
    F.push({ k: 'QRS duration', v: `${Math.round(qrs)} ms`, d: wide ? 'wide (≥120 ms)' : 'narrow' });
    F.push({ k: 'Frontal QRS axis', v: `${Math.round(axis)}°`, d: axisLabel(axis) });
    if (m.pr != null) F.push({ k: 'PR interval', v: `${Math.round(m.pr)} ms`, d: m.pr > 200 ? 'prolonged (>200 ms): first-degree AV delay' : 'normal range' });
    if (m.qt && !(qrs >= 120 && hr > 100)) F.push({ k: 'QT / QTc (Bazett)', v: `${Math.round(m.qt)} / ${Math.round(m.qtc)} ms`, d: 'tangent method on the lead with the largest T wave' });

    const v1 = ar.V1, v6 = ar.V6;
    const prec = ['V1', 'V2', 'V3', 'V4', 'V5', 'V6'].filter(k => ar[k] != null);
    const allPos = prec.length >= 5 && prec.every(k => ar[k] > 0), allNeg = prec.length >= 5 && prec.every(k => ar[k] < 0);
    let transition = null; for (const k of prec) if (ar[k] > 0) { transition = k; break; }
    const inferior = ['II', 'III', 'aVF'].filter(k => ar[k] != null);
    const infPos = inferior.length && inferior.every(k => ar[k] > 0), infNeg = inferior.length && inferior.every(k => ar[k] < 0);

    // --- rhythm class
    if (wide && hr > 100 && !m.pPresent && irr < 0.12) {
      sc.rhythm = 'vt';
      F.push({ k: 'Rhythm', v: 'Wide-complex regular tachycardia, no consistent P waves', d: 'treated as monomorphic VT (aberrant SVT cannot be excluded from the surface ECG alone)', ref: 'Josephson & Callans 2005' });
      sc.vt = localizeVT(m, F, { v1, allPos, allNeg, transition, infPos, infNeg, axis, qrs });
    } else if (!m.pPresent && irr >= 0.12) {
      sc.rhythm = 'af';
      F.push({ k: 'Rhythm', v: 'Irregularly irregular, no discrete P waves', d: 'atrial fibrillation pattern: chaotic atrial activation with irregular AV-nodal conduction' });
    } else if (!m.pPresent && hr < 50 && !wide) {
      sc.rhythm = 'junctional';
      F.push({ k: 'Rhythm', v: 'Slow narrow-complex rhythm without P waves', d: 'modelled as junctional (His-bundle) escape' });
    } else {
      F.push({ k: 'Rhythm', v: m.pPresent ? (hr > 100 ? 'Sinus tachycardia' : hr < 60 ? 'Sinus bradycardia' : 'Sinus rhythm') : 'Supraventricular rhythm (P waves not clearly identified)', d: m.pPresent ? 'P wave precedes each QRS' : 'atrial activation modelled from the sinus node' });
    }

    // --- intraventricular conduction (for conducted rhythms)
    if (sc.rhythm !== 'vt') {
      const I = ar.I, aVL = ar.aVL;
      const v1Term = amp.V1 ? amp.V1.term : null, v6Term = amp.V6 ? amp.V6.term : null, iTerm = amp.I ? amp.I.term : null;
      const rbbbPat = (pos(v1Term) && neg(iTerm ?? v6Term));
      if (!wide && qrs >= 100 && rbbbPat) { sc.blocks.RBB = 1; F.push({ k: 'Conduction', v: 'Incomplete / borderline right bundle branch block', d: 'terminal positive V1 forces with terminal S in I/V6 at QRS 100–119 ms; modelled as RBB conduction block' }); }
      if (wide) {
        const lbbb = neg(v1) && (amp.V1 ? amp.V1.R < 0.25 : true) && pos(v6 ?? I) && pos(I ?? v6) && (amp.I ? amp.I.init > -2 : true);
        const rbbb = (pos(v1Term) && neg(iTerm ?? v6Term)) || (pos(v1) && neg(v6Term));
        if (lbbb) {
          sc.blocks.LBB = 1;
          const strict = qrs >= 130 && ((amp.I && amp.I.extrema > 0) || (amp.aVL && amp.aVL.extrema > 0) || (amp.V5 && amp.V5.extrema > 0) || (amp.V6 && amp.V6.extrema > 0));
          F.push({ k: 'Conduction', v: 'Left bundle branch block', d: `QS/rS in V1 with broad positive I/V6 and no septal q${strict ? '; QRS ≥130 ms with mid-QRS notching (Strauss criteria met)' : ''}. LV activated through the septum from the right (transseptal ~40 ms), posterolateral wall last.`, ref: 'Sundar et al., LBBB-associated cardiomyopathy review' });
        } else if (rbbb) {
          sc.blocks.RBB = 1;
          F.push({ k: 'Conduction', v: 'Right bundle branch block', d: 'terminal positive forces in V1 with terminal S in I/V6: RV activated late via the septum and working myocardium' });
        } else {
          sc.myoCV = 0.45;
          F.push({ k: 'Conduction', v: 'Non-specific intraventricular conduction delay', d: 'modelled as slowed myocardial conduction (0.45 m/s)' });
        }
      }
      if (axis <= -45 && !sc.blocks.LBB) { sc.blocks.LAF = 1; F.push({ k: 'Fascicles', v: 'Left anterior fascicular block pattern', d: `axis ${Math.round(axis)}° (≤ −45°): anterosuperior LV wall activated late via the posterior fascicle` }); }
      else if (axis >= 100 && !sc.blocks.LBB && !sc.blocks.RBB) { sc.blocks.LPF = 1; F.push({ k: 'Fascicles', v: 'Left posterior fascicular block pattern', d: `axis ${Math.round(axis)}° (≥ +100°) — exclude RV hypertrophy/lateral infarction clinically` }); }
      if (m.pr != null) sc.pr = m.pr;
      if (m.pr != null && m.pr > 200) sc.notes.push('First-degree AV block: AV-nodal delay lengthened in the model');
    }
    if (m.qt) sc.qt = m.qt;
    sc.qrs = qrs;
    return { scenario: sc, findings: F };
  }

  function axisLabel(a) {
    if (a >= -30 && a <= 90) return 'normal';
    if (a < -30 && a >= -90) return 'left axis deviation (superior)';
    if (a > 90 && a <= 180) return 'right axis deviation (inferior-rightward)';
    return 'extreme (northwest) axis';
  }

  // VT exit-site regionalisation (Josephson & Callans 2005; Haqqani 2009; outflow-tract algorithm, V2 transition)
  function localizeVT(m, F, f) {
    const ar = m.area, amp = m.amp;
    const rbbbLike = f.v1 > 0;
    const sup = f.infNeg, inf = f.infPos;
    const I = ar.I, aVR = ar.aVR, aVL = ar.aVL;
    const latL = ['V4', 'V5', 'V6'].filter(k => amp[k]); const domS = k => amp[k].R < Math.abs(amp[k].S); const qsLateral = latL.filter(domS).length >= 2 && (!amp.V6 || domS('V6'));
    const r = { segments: [], layer: 'endo', why: [] };
    const say = (t, ref) => r.why.push({ t, ref });
    say(`${rbbbLike ? 'RBBB-like (V1 positive)' : 'LBBB-like (V1 negative)'} morphology → ${rbbbLike ? 'left-ventricular exit' : 'right ventricle or LV septum'}`, 'Josephson & Callans 2005');
    if (f.qrs < 140) say('relatively narrow VT → septal exit with early His-Purkinje access', 'Josephson & Callans 2005');
    if (rbbbLike) {
      if (f.allPos) { r.segments = [4, 5, 3]; say('positive precordial concordance → posterobasal LV / mitral annulus', 'Josephson & Callans 2005'); }
      else if (sup && qsLateral) {
        r.segments = (aVR != null && aVL != null && aVR > aVL) ? [16, 15, 11, 17] : [13, 14, 16, 17];
        say('superior axis with negative V4–V6 → apical exit' + ((aVR > aVL) ? '; dominant aVR over aVL → apical posterolateral' : ''), 'Josephson & Callans 2005');
      } else if (sup) { r.segments = I != null && I < 0 ? [11, 5, 10] : [10, 4, 9]; say('superior axis → inferior wall' + (I < 0 ? '; negative lead I → lateral' : ' (posteromedial)'), 'Haqqani 2009, Table 1'); }
      else if (inf) { r.segments = I != null && I < 0 ? [6, 12, 1] : [1, 7, 2]; say('inferior axis → basal/superior LV' + (I < 0 ? '; negative lead I → anterolateral (mitral annulus)' : ' (anterior/upper septal)'), 'Haqqani 2009, Table 1'); }
      else { r.segments = [12, 11, 7]; say('indeterminate axis → mid LV free wall', 'Sapp 2017 segments'); }
    } else {
      if (inf) {
        const t = f.transition;
        const early = t === 'V1' || t === 'V2', late = t === 'V4' || t === 'V5' || t === 'V6' || t == null;
        if (late) { r.segments = [23]; say(`LBBB with inferior axis and late transition (${t || 'none'}) → RV outflow tract`, 'Haqqani 2009; outflow-tract algorithm'); if (I != null && I > 0) say('positive lead I → posterior (septal-side) RVOT', 'Haqqani 2009'); else say('negative/isoelectric lead I → anterior RVOT', 'Haqqani 2009'); }
        else if (early) { r.segments = [2, 1]; say(`LBBB inferior axis with early transition (${t}) → LV outflow / aortic cusp region (basal anteroseptal LV)`, 'Haqqani 2009; Betensky V2 transition ratio'); }
        else { r.segments = [23, 2]; say('transition at V3 → RVOT vs LVOT (V2 transition ratio needed against sinus beat)', 'Betensky et al. via outflow-tract VT slides'); }
      } else if (sup) {
        if (f.allNeg) { r.segments = [14, 17, 13]; say('negative precordial concordance → apical septum', 'Josephson & Callans 2005'); }
        else { r.segments = [3, 9]; say('LBBB with left-superior axis → inferobasal septum', 'Josephson & Callans 2005'); }
      } else { r.segments = [9, 8, 21]; say('LBBB with intermediate axis → mid septum / RV', 'Josephson & Callans 2005'); }
    }
    // epicardial clue: slurred initial forces (pseudo-delta)
    const init = ['V1', 'V2', 'V3', 'V4', 'V5', 'V6'].map(k => amp[k]).filter(Boolean);
    if (init.length && m.qrs > 160 && init.every(a => Math.abs(a.init) < 0.35 * (Math.abs(a.R) + Math.abs(a.S)) * 40)) { /* weak heuristic */ }
    F.push({ k: 'VT exit region', v: r.segments.map(s => SEGNAME[s]).join(' / '), d: r.why.map(w => w.t).join('; '), ref: r.why.map(w => w.ref).filter((v, i, a) => a.indexOf(v) === i).join('; ') });
    return r;
  }

  const api = { interpret, SEGNAME };
  if (typeof module !== 'undefined') module.exports = api; else root.ECGInterpret = api;
})(this);
