# ConductionSim.org

Educational web app: upload a 12-lead EKG (PDF/JPEG/PNG) and watch the matching cardiac conduction sequence on an interactive 3D heart. Everything runs in the visitor's browser — there is no server code, database or build step.

Hosted on Porkbun Static Hosting with GitHub Connect: every commit to `main` is published to https://conductionsim.org automatically. The files must stay at the repository root.

## Files
- `index.html` simulator (site root) · `valdes.html` Valdés curves: 3D (lead A, lead B, time) loops for the 16 orthogonal lead pairs, drawn from the EKG open in the simulator (handed over in the tab's sessionStorage) · `crt.html` CS lead: quadripolar coronary-sinus lead placement and CRT pacing on the simulator's heart (paced 12-lead, fused activation map, site heatmap, three suggested placements), from the model fitted to the shared EKG · `sim.html` redirect to the root · `about.html` limitations, references, credits and privacy · `privacy.html` forwards to `about.html#privacy` · `404.html`
- `js/engine.js` conduction + forward-EKG model · `js/digitizer.js` EKG image reader · `js/interpret.js` rule-based interpretation · `js/sim.js` interface and 3D renderer · `js/valdes.js` Valdés-curve page (16-panel renderer) · `js/crtmodel.js` CS lead and pacing model · `js/crt.js` CS lead page
- `assets/heart.bin`, `assets/heart.json` packed heart geometry and conduction system
- `samples/` sample EKGs: PTB-XL recordings plotted with ECG-Image-Kit (CC BY 4.0; credited on `about.html`) plus one computer-generated VT · `img/` icons and preview images · `css/site.css`
- `vendor/pdfjs/` PDF.js (Mozilla, Apache-2.0)

## Local preview
`python3 -m http.server 8000` in this folder, then open http://localhost:8000

## Credits
Sample EKGs: PTB-XL (Wagner et al., PhysioNet), CC BY 4.0, plotted with ECG-Image-Kit (BSD 3-Clause).
Heart geometry: "Anatomically Correct Human Heart" by Pigcraft (Sketchfab), CC BY 4.0 — remeshed and segmented. Scientific references are listed on `about.html`.

Educational use only — not a medical device.
