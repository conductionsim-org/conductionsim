# ConductionSim.org

Educational web app: upload a 12-lead EKG (PDF/JPEG/PNG) and watch the matching cardiac conduction sequence on an interactive 3D heart. Everything runs in the visitor's browser — there is no server code, database or build step.

Hosted on Porkbun Static Hosting with GitHub Connect: every commit to `main` is published to https://conductionsim.org automatically. The files must stay at the repository root.

## Files
- `index.html` simulator v2 (site root: heart, EKG upload, Waves / Curves / Lead Lab modules; Frank's and Valdés orthogonal curves live in Curves) · `classic.html` the previous simulator · `valdes.html`, `vcg.html` redirects to the root (their functions moved into Curves and Lead Lab) · `sim.html` redirect to the root · `about.html` limitations, references, credits and privacy · `privacy.html` forwards to `about.html#privacy` · `404.html`
- `js/engine.js` conduction + forward-EKG model · `js/digitizer.js` EKG image reader · `js/interpret.js` rule-based interpretation · `js/sim.js` interface and 3D renderer · `js/v2.js` v2 interface and renderer · `js/vcgmath.js` Frank (Kors) and lead-axis maths · `css/v2.css` + `css/v2-light.css`, `css/site.css` + `css/site-light.css` dark and light themes (the light files load only when the device prefers light)
- `assets/heart.bin`, `assets/heart.json` packed heart geometry and conduction system
- `samples/` sample EKGs: PTB-XL recordings plotted with ECG-Image-Kit (CC BY 4.0; credited on `about.html`) plus one computer-generated VT · `img/` icons and preview images · `css/site.css`
- `vendor/pdfjs/` PDF.js (Mozilla, Apache-2.0)

## Local preview
`python3 -m http.server 8000` in this folder, then open http://localhost:8000

## Credits
Sample EKGs: PTB-XL (Wagner et al., PhysioNet), CC BY 4.0, plotted with ECG-Image-Kit (BSD 3-Clause).
Heart geometry: "Anatomically Correct Human Heart" by Pigcraft (Sketchfab), CC BY 4.0 — remeshed and segmented. Scientific references are listed on `about.html`.

Educational use only — not a medical device.
