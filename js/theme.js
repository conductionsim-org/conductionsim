// light / dark theme: follows the device until the visitor picks one with the theme button; the pick is kept
// (localStorage) for every page. Loaded in <head> right after the stylesheets so the page never paints in the wrong theme.
// The light stylesheet is the <link id="css-light">; v2.js reads window.CSTheme.light for the colours it draws in code.
(function () {
  'use strict';
  const KEY = 'conductionsim-theme';
  let pick = null; try { pick = localStorage.getItem(KEY); } catch (e) {}
  if (pick !== 'light' && pick !== 'dark') pick = null;
  const mq = window.matchMedia ? matchMedia('(prefers-color-scheme: light)') : null;
  const light = pick ? pick === 'light' : !!(mq && mq.matches);
  const link = document.getElementById('css-light');
  if (link && pick) link.media = light ? 'all' : 'not all';
  document.documentElement.dataset.theme = light ? 'light' : 'dark';
  window.CSTheme = { light, fixed: !!pick };
  // the button: save the other theme and reload (colours drawn in code are chosen once at start); the simulator
  // keeps the EKG that was open across that reload
  const bind = () => {
    const b = document.getElementById('theme-btn'); if (!b) return;
    const lbl = light ? 'Switch to dark mode' : 'Switch to light mode';
    b.setAttribute('aria-label', lbl); b.title = lbl;
    b.addEventListener('click', () => {
      try { localStorage.setItem(KEY, light ? 'dark' : 'light'); sessionStorage.setItem('conductionsim-keep', '1'); } catch (e) {}
      location.reload();
    });
  };
  document.readyState === 'loading' ? document.addEventListener('DOMContentLoaded', bind) : bind();
})();
