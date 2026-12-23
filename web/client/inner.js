// Starts the scene of an inner page, and the small motions around it.
import './site.js';
import { mount } from './stage.js';

const canvas = document.querySelector('canvas[data-shape]');
export const stage = canvas ? mount(canvas) : null;

// Numbers count up once when they come into view. The real value is already in the page.
const still = matchMedia('(prefers-reduced-motion: reduce)').matches;
const seen = new IntersectionObserver((list) => list.forEach((e) => {
  if (!e.isIntersecting) return;
  seen.unobserve(e.target);
  e.target.classList.add('in');
}), { rootMargin: '0px 0px -8% 0px' });
if (!still) document.querySelectorAll('.rise').forEach((el) => { el.classList.add('wait'); seen.observe(el); });

// The contents list follows the reader.
const links = [...document.querySelectorAll('.docs nav a')];
if (links.length) {
  const heads = links.map((a) => document.getElementById(a.hash.slice(1)));
  const follow = () => {
    let k = 0;
    heads.forEach((h, i) => { if (h && h.getBoundingClientRect().top < innerHeight * 0.42) k = i; });
    links.forEach((a, i) => a.toggleAttribute('aria-current', i === k));
  };
  addEventListener('scroll', follow, { passive: true });
  follow();
}
