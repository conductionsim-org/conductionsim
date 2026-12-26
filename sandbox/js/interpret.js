// Rule-based interpretation of measured 12-lead features -> conduction scenario for the 3D model.
// Criteria follow the uploaded literature (Josephson & Callans 2005; Haqqani 2009; Sapp 2017;
// Ponnusamy et al. LBBB review; Boulakia 2009; Kloosterman 2025).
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
    if (m.quality != null && m.quality < 0.5) { sc.lowQuality = true; F.push({ k: 'Tracing quality', v: 'Low: treat the rhythm call with caution', d: `only ${Math.round(m.quality * 100)} % of beats match their lead's own template, so the extracted traces are noisy. Check the overlay and the ▼ P-wave markers (edit them if needed), or use a flatter, better-lit photo or a PDF.` }); }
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

    // --- rhythm class (beat-by-beat P waves, AV relationship, atrial spectrum)
    const R = classifyRhythm(m, irr);
    let dx = R.dx;
    // a P wave that sits inside the preceding T wave of a fast regular wide-complex rhythm cannot be told apart from
    // repolarisation: treat the rhythm as VT until proven otherwise (Josephson & Callans)
    const pInT = R.organisedP && wide && hr >= 130 && m.pr != null && (m.rrMed - m.pr) < 450 * Math.sqrt(m.rrMed / 1000);
    if (wide && hr > 100 && (!R.organisedP || pInT) && irr < 0.12 && dx !== 'afl') {
      dx = 'vt'; sc.rhythm = 'vt';
      F.push({ k: 'Rhythm', v: 'Wide-complex regular tachycardia, no consistent P waves', d: 'treated as monomorphic VT (aberrant SVT cannot be excluded from the surface ECG alone)', ref: 'Josephson & Callans 2005' });
      sc.vt = localizeVT(m, F, { v1, allPos, allNeg, transition, infPos, infNeg, axis, qrs });
    } else {
      sc.rhythm = R.rhythm; Object.assign(sc, R.sc || {});
      F.push({ k: 'Rhythm', v: R.label, d: R.detail, ref: R.ref });
      if (R.extra) for (const e of R.extra) F.push(e);
    }
    const pCount = m.pBeats ? m.pBeats.length : 0;
    if (m.av) F.push({ k: 'P waves', v: `${pCount} found${m.edited ? ' (edited)' : ''}`, d: m.av.ppMed ? `atrial cycle ${Math.round(m.av.ppMed)} ms (${Math.round(60000 / m.av.ppMed)}/min); ${Math.round(m.av.fracCond * 100)} % of QRS complexes have a P wave 80–480 ms before them${m.av.blocked ? `; ${m.av.blocked} P wave${m.av.blocked > 1 ? 's' : ''} not followed by a QRS` : ''}` : 'no regular atrial activity identified' });
    if (m.aw && m.aw.pAxis != null && R.organisedP) F.push({ k: 'P-wave axis', v: `${Math.round(m.aw.pAxis)}°`, d: (m.aw.pAxis >= -15 && m.aw.pAxis <= 90 ? 'within the sinus range (0 to +75°)' : 'outside the sinus range: the atria are activated from an ectopic site') + (R.atrialOrigin ? `; ectopic-focus probability ${Math.round(R.atrialOrigin.p * 100)} %` : '') });
    if (R.organisedP && sc.rhythm !== 'vt') taFinding(m, F);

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
          F.push({ k: 'Conduction', v: 'Left bundle branch block', d: `QS/rS in V1 with broad positive I/V6 and no septal q${strict ? '; QRS ≥130 ms with mid-QRS notching (Strauss criteria met)' : ''}. LV activated through the septum from the right (transseptal ~40 ms), posterolateral wall last.`, ref: 'Ponnusamy et al., LBBB-associated cardiomyopathy review' });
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
    // early repolarisation pattern: J waves >= 0.1 mV in >= 2 contiguous inferior or lateral leads, QRS < 120 ms
    if (sc.rhythm !== 'vt' && qrs < 120 && m.jw) {
      const has = l => !!m.jw[l], pairs = (g) => g.slice(1).some((l, k) => has(l) && has(g[k]));
      const inf = pairs(['II', 'aVF', 'III']), lat = pairs(['aVL', 'I']) || pairs(['V4', 'V5', 'V6']) || (has('I') && has('V6')) || (has('I') && has('aVL'));
      if (inf || lat) {
        const leads = Object.keys(m.jw).filter(l => ['II', 'III', 'aVF', 'I', 'aVL', 'V4', 'V5', 'V6'].includes(l));
        const region = inf && lat ? 'inferolateral' : inf ? 'inferior' : 'lateral';
        const mx = Math.max(...leads.map(l => m.jw[l].amp));
        sc.er = { region, notch: Math.min(0.16, 0.06 + 0.25 * mx), apdShort: 40 };
        F.push({ k: 'Repolarization', v: `Early repolarization pattern (${region} J waves)`, d: `J-point notching/slurring ≥ 0.1 mV in ${leads.join(', ')} (max ${mx.toFixed(2)} mV). Modelled as a phase-1 notch with early repolarization in the ${region} LV epicardium, activation unchanged (Zhang et al. 2017). Benign in most people; clinical context decides.` });
      }
    }
    if (m.qt) sc.qt = m.qt;
    sc.qrs = qrs;
    return { scenario: sc, findings: F, dx };
  }

  // Atrial origin of a 1:1 P-wave rhythm. Sinus P waves point down and to the left (frontal axis 0-75°, upright in II).
  // At fast rates, P and Ta (atrial repolarization) wave measures from lead II also separate sinus from atrial
  // tachycardia: Bhardwaj et al. 2026 (Biomed Eng 71:739, Table 3, 50 SiT vs 20 AT) found AT to have smaller P waves
  // (57 vs 96 µV), an earlier P peak (38 vs 50 ms), a larger P duration/amplitude (1.7 vs 1.0 ms/µV), a smaller Ta wave
  // (29 vs 60 µV) and a much larger Ta duration/amplitude (13.9 vs 4.6 ms/µV). Their classifier (extra trees, 99 %) is
  // not reproduced; the class means and SDs are used as a naive-Bayes likelihood ratio, halved because the features are
  // correlated, each capped, and added to the P-axis evidence and a prior favouring sinus (~12 % ectopic).
  const SIT_AT = {
    pAmp: [95.66, 42.76, 57.35, 42.92], pPeak: [49.92, 13.97, 38.3, 19], pDurAmp: [1, 0.65, 1.72, 0.98],
    taAmp: [59.64, 21, 28.9, 23], taDurAmp: [4.61, 2, 13.87, 11]
  };
  const gll = (x, mu, sd) => -Math.log(sd) - 0.5 * ((x - mu) / sd) ** 2;
  function atrialOrigin(m) {
    const aw = m.aw; if (!aw || !aw.main) return null;
    const L = aw.leads.II || aw.main, why = []; let llr = -2.0, feat = null;
    if (aw.pAxis != null) {
      const ax = aw.pAxis, normal = ax >= -15 && ax <= 90;
      if (normal) llr -= 1.0; else { llr += 3.0; why.push(`P axis ${Math.round(ax)}° (sinus 0 to +75°)`); }
    } else if (aw.leads.II) { if (aw.leads.II.pAmp < 0) { llr += 2.5; why.push('inverted P in II'); } }
    if (m.hr >= 100 && L.pAmp > 0) {
      const x = { pAmp: L.pAmp, pPeak: L.pPeak, pDurAmp: L.pDur / L.pAmp };
      if (L.ta) { x.taAmp = L.ta.amp; x.taDurAmp = L.ta.durAmp; }
      let f = 0; feat = {};
      for (const k in x) { const [a, b, c, d] = SIT_AT[k], v = Math.max(-1.2, Math.min(1.2, gll(x[k], c, d) - gll(x[k], a, b))); feat[k] = v; f += v; }
      llr += 0.5 * f;
      if (f > 1) why.push(`P${L.ta ? '/Ta' : ''} wave measures closer to atrial than to sinus tachycardia`);
    }
    const p = 1 / (1 + Math.exp(-llr));
    return { p, llr, ectopic: p > 0.5, axis: aw.pAxis, why: why.join('; ') || 'P axis and shape within the sinus range', feat };
  }
  // Ta wave finding: rate-related PR and ST depression that follow one arc are atrial repolarization, not ischaemia
  // (Bhardwaj et al. 2026; Sapin et al. 1991)
  function taFinding(m, F) {
    const aw = m.aw, L = aw && (aw.leads.II || aw.main); if (!L || !L.ta) return;
    const ta = L.ta, f1 = v => Math.round(v);
    let d = `reconstructed under the QRS with a cubic spline through the PR and ST segments: amplitude ${f1(ta.amp)} µV (P ${f1(Math.abs(L.pAmp))} µV), duration ${f1(ta.dur)} ms (P ${f1(L.pDur)} ms), peak ${f1(ta.peak)} ms after the end of P`;
    const prDep = ta.curve.length ? (ta.curve.find(c => c[0] >= m.on - Math.round(0.012 * m.fs)) || ta.curve[0]) : null;
    const prDev = prDep ? (prDep[1] - ta.base) * 1000 : 0;
    const arc = ta.stAt60 < -40 && Math.sign(L.pAmp) > 0 && prDev < -0.3 * Math.abs(ta.stAt60);
    if (m.hr < 95 && !arc) return;   // at normal rates the Ta wave is hidden and the estimate adds nothing
    if (arc) d += `. ST depression at J+60 ms (${f1(ta.stAt60)} µV in ${aw.leads.II ? 'II' : 'the P lead'}) continues the PR-segment depression on one arc: consistent with atrial repolarization rather than ischaemia, especially at fast rates`;
    F.push({ k: 'Atrial repolarization (Ta)', v: m.hr >= 95 ? 'Ta wave visible in the PR and ST segments' : 'Ta wave estimate (usually hidden at normal rates)', d, ref: 'Bhardwaj et al., Biomed Eng 2026;71:739' });
  }

  // Rhythm from beat-level features. dx is a coarse class (sinus, 1avb, pac, af, afl, 2avb, 3avb, junctional, other);
  // rhythm/sc drive the 3D model.
  function classifyRhythm(m, irr) {
    const av = m.av || { nP: 0, fracCond: 0 }; const fs = m.fs; const nQ = m.nBeats; const rr = m.rr || [];
    const spec = (m.atrial && m.atrial.spec) || [];
    // flutter waves: the QRS-cancelled atrial signal repeats every 150-300 ms (and again at twice that lag)
    const fl = spec.filter(s => s.acLag && s.acLag < 0.3 && Math.min(s.ac, s.ac2) >= 0.52).sort((a, b) => Math.min(b.ac, b.ac2) - Math.min(a.ac, a.ac2))[0];
    const ppReg = av.ppCV != null && av.ppCV < 0.16;
    const atrialRate = av.ppMed ? 60000 / av.ppMed : null;
    const organisedP = av.fracCond >= 0.6 && (av.prSD == null || av.prSD < 60);
    const out = { organisedP };
    const hrTxt = m.hr > 100 ? 'tachycardia' : m.hr < 60 ? 'bradycardia' : 'rhythm';
    // premature narrow beats (PACs): early by >18 % against the local cycle, followed by a longer pause
    const qrsBeats = (m.beats || []).map(b => b.qrs); const qMed = qrsBeats.length ? qrsBeats.slice().sort((a, b) => a - b)[qrsBeats.length >> 1] : 100;
    // PAC: an early narrow beat preceded by an early P wave (P-P shorter than the sinus cycle), then a longer pause
    let pacs = 0, pvcs = 0; const B = m.beats || [];
    const condP = B.map(b => b.p).filter(t => t != null); const ppC = []; for (let i = 1; i < condP.length; i++) ppC.push(condP[i] - condP[i - 1]);
    const ppRef = ppC.length ? ppC.slice().sort((a, b) => a - b)[ppC.length >> 1] : null;
    for (let k = 1; k < rr.length; k++) {
      const loc = [rr[k - 2], rr[k + 1], rr[k + 2]].filter(v => v != null); const ref = loc.length ? loc.sort((a, b) => a - b)[loc.length >> 1] : m.rrMed;
      if (!(rr[k - 1] < 0.82 * ref && rr[k] > rr[k - 1] * 1.12)) continue;
      const b = B[k], a = B[k - 1]; if (!b || b.e < 0.25) continue;
      if (b.qrs > qMed * 1.3 + 15) { pvcs++; continue; }
      const earlyP = b.p != null && a && a.p != null && ppRef && (b.p - a.p) < 0.86 * ppRef && b.pr >= 70 && b.pr <= 320;
      if (earlyP) pacs++;
    }
    // 1. atrial flutter: organised atrial activity at 215-410/min
    const flutterByP = atrialRate && atrialRate >= 215 && atrialRate <= 420 && ppReg && av.nP >= 1.6 * nQ;
    if (fl || (flutterByP && !organisedP)) {
      const fRate = fl ? 60 / fl.acLag : atrialRate; const ratio = Math.max(1, Math.round(m.rrMed / (60000 / fRate)));
      return Object.assign(out, { dx: 'afl', rhythm: 'afl', label: `Atrial flutter${irr < 0.1 ? `, ~${ratio}:1 conduction` : ' with variable conduction'}`, detail: `organised atrial waves at ~${Math.round(fRate)}/min${fl ? ` (cycle ${Math.round(fl.acLag * 1000)} ms in ${fl.lead}, repeat correlation ${fl.ac.toFixed(2)})` : ''}; macro-reentry around the tricuspid annulus in the model`, sc: { flutter: { rate: fRate, ratio: irr < 0.1 ? ratio : 0 } } });
    }
    // 2. AV block with more P waves than QRS complexes and a regular atrial rhythm
    if (av.nP >= 1.25 * nQ && ppReg && atrialRate && atrialRate < 215) {
      // AV dissociation: PR wanders, or a regular ventricular rhythm whose cycle is not a whole multiple of the P-P cycle
      const ratioRP = m.rrMed / av.ppMed, frac = Math.abs(ratioRP - Math.round(ratioRP));
      if (av.prSD == null || av.prSD > 50 || (m.rrCV < 0.1 && frac > 0.2 && av.prSD > 30)) {
        return Object.assign(out, { dx: '3avb', rhythm: 'chb', label: 'Complete (third-degree) AV block', detail: `P waves at ${Math.round(atrialRate)}/min march through independently of the QRS complexes (${Math.round(m.hr)}/min); PR varies (SD ${av.prSD ? Math.round(av.prSD) : '—'} ms)`, sc: { atrialRate, escape: m.qrs >= 120 ? 'ventricular' : 'junctional' } });
      }
      return Object.assign(out, secondDegree(m, av, atrialRate));
    }
    // 3. P waves conducted to most beats
    if (organisedP) {
      // a blocked P wave counts only inside a pause (RR >= 1.5x the conducted cycle)
      const pause = rr.some(v => v >= 1.5 * m.rrMed);
      if (av.blocked >= 1 && pause && atrialRate && atrialRate < 215 && pacs === 0) return Object.assign(out, secondDegree(m, av, atrialRate));
      if (pacs >= 1) return Object.assign(out, { dx: 'pac', rhythm: 'sinus', label: `Sinus ${hrTxt} with premature atrial complex${pacs > 1 ? 'es' : ''} (${pacs})`, detail: 'early narrow beats preceded by an atrial wave, followed by a non-compensatory pause', sc: { pacs } });
      if (m.pr != null && m.pr > 200) return Object.assign(out, { dx: '1avb', rhythm: 'sinus', label: `Sinus ${hrTxt} with first-degree AV block`, detail: `PR ${Math.round(m.pr)} ms (> 200 ms), every P wave conducted` });
      const sa = irr >= 0.08 && m.rrCV > 0.06;
      const ao = atrialOrigin(m);
      if (ao) out.atrialOrigin = ao;
      if (ao && ao.ectopic && !sa) {
        const tach = m.hr > 100;
        return Object.assign(out, { dx: tach ? 'at' : 'ear', rhythm: 'atrial', label: tach ? 'Atrial tachycardia (ectopic atrial focus)' : 'Ectopic atrial rhythm', detail: `every QRS is preceded by a P wave of non-sinus origin: ${ao.why}; estimated probability of an ectopic focus ${Math.round(ao.p * 100)} %`, ref: 'P-wave axis; P and Ta features after Bhardwaj et al. 2026' });
      }
      return Object.assign(out, { dx: 'sinus', rhythm: 'sinus', label: sa ? 'Sinus arrhythmia' : `Sinus ${hrTxt}`, detail: 'a P wave with a constant PR interval precedes each QRS' });
    }
    // 4. no organised P waves
    if (irr >= 0.1 || (fl == null && spec.some(s => s.oi < 0.3) && irr >= 0.07)) return Object.assign(out, { dx: 'af', rhythm: 'af', label: 'Atrial fibrillation', detail: 'irregularly irregular ventricular response without a consistent P wave before the QRS', extra: [] });
    if (m.hr < 60 && m.qrs < 120) return Object.assign(out, { dx: 'junctional', rhythm: 'junctional', label: 'Slow narrow-complex rhythm without P waves', detail: 'modelled as junctional (His-bundle) escape' });
    return Object.assign(out, { dx: 'other', rhythm: 'sinus', label: 'Supraventricular rhythm (P waves not clearly identified)', detail: 'atrial activation modelled from the sinus node; add or remove P-wave markers on the tracing to refine' });
  }

  // second-degree AV block subtype from the PR sequence around blocked P waves
  function secondDegree(m, av, atrialRate) {
    const per = av.perBeat || []; const prs = per.map(p => p.pr);
    const ratio = av.nP / Math.max(1, m.nBeats);
    let wenck = 0, fixed = 0;
    for (let k = 1; k < per.length; k++) {
      const a = prs[k - 1], b = prs[k]; if (a == null || b == null) continue;
      // a beat that follows a dropped P: the PR shortens after the pause in Wenckebach, stays fixed in Mobitz II
      const gap = (m.rr[k - 1] || 0) > 1.5 * (av.ppMed || 1e9);
      if (gap) { if (a - b > 40) wenck++; else if (Math.abs(a - b) <= 25) fixed++; }
    }
    if (Math.abs(ratio - 2) < 0.25 && m.rrCV < 0.08) return { dx: '2avb', rhythm: 'avb2', label: 'Second-degree AV block, 2:1 conduction', detail: `every other P wave (atrial rate ${Math.round(atrialRate)}/min) is not conducted; Mobitz type cannot be determined from 2:1 conduction`, sc: { atrialRate, avPattern: '2:1' } };
    if (wenck > fixed) return { dx: '2avb', rhythm: 'wenck', label: 'Second-degree AV block, Mobitz I (Wenckebach)', detail: 'PR lengthens progressively until a P wave is not conducted; the first PR after the pause is shorter', sc: { atrialRate, avPattern: 'wenck', prMin: Math.min(...prs.filter(v => v != null)), prMax: Math.max(...prs.filter(v => v != null)) } };
    return { dx: '2avb', rhythm: 'mobitz2', label: 'Second-degree AV block, Mobitz II', detail: 'P waves are dropped without prior PR prolongation (constant PR in conducted beats)', sc: { atrialRate, avPattern: 'mobitz2', conductRatio: Math.round(ratio * 10) / 10 } };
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
