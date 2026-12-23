import './site.js';
import { payFlow } from './flows.js';
import { start } from './scene.js';

const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
const canvas = document.querySelector('#scene');
let scene = null;
const begin = () => { scene = start(canvas, [...document.querySelectorAll('[data-step]')], { reduced }); };
// The lettering on the coin is drawn with the page's own typeface.
const font = document.fonts?.load ? document.fonts.load('600 100px "Inter Variable"', '5SOL') : Promise.resolve();
Promise.race([font, new Promise((r) => { setTimeout(r, 1500); })]).then(begin, begin);

payFlow(document.querySelector('#send'), {
  kind: 'send',
  onProof: { start: () => scene?.sealing(), end: () => scene?.settle() },
});
