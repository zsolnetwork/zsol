// The scene beside an inner page: the same grains as on the front page, gathering into that page's object.
// A page marks its canvas with data-shape. Sections marked data-shape below it change the object as they
// scroll by, and sections marked data-pick choose a sheet of the stack.
import {
  WebGLRenderer, Scene, PerspectiveCamera, BufferGeometry, BufferAttribute, Points, ShaderMaterial, Color, Group, Mesh,
  BoxGeometry, CylinderGeometry, SphereGeometry, Vector2, NormalBlending,
} from 'three';
import { vertex, fragment, invisible } from './scene.js';
import * as shapes from './shapes.js';

// r: half the size that must fit, up: height of the camera, y: shift, yaw: resting turn, sway: how far it swings.
const LOOK = {
  dust: { r: 4.4, up: 1, y: 0, yaw: 0, sway: 0 },
  seal: { r: 2.65, up: 0.4, y: 0, yaw: 0, sway: 0 },
  key: { r: 3.0, up: 1.4, y: 0.15, yaw: -0.15, sway: 0.5 },
  chain: { r: 3.45, up: 2.9, y: 0.05, yaw: 0, sway: 0.1 },
  papers: { r: 3.45, up: 6.5, y: 0, yaw: -0.5, sway: 0.22 },
  attack: { r: 3.5, up: 4, y: 0, yaw: 0.6, spin: 0.16 },
  tree: { r: 4.4, up: 2, y: -0.1, yaw: 0, sway: 0.18 },
  block: { r: 4.1, up: 5, y: 0, yaw: 0, sway: 0 },
  ring: { r: 4.5, up: 7, y: 0.75, yaw: 0, spin: 0.07 },
  supply: { r: 3.15, up: 0.6, y: 0.1, yaw: 0, sway: 0.16 },
  bridge: { r: 5.65, up: 4.4, y: 0.45, yaw: -0.42, sway: 0.12 },
  curve: { r: 4.4, up: 5, y: 0, yaw: 0, sway: 0.2 },
};

const box = (w, h, d, at, yaw = 0) => {
  const m = new Mesh(new BoxGeometry(w * 0.97, h * 0.97, d * 0.97), invisible());
  m.position.set(...at);
  m.rotation.y = yaw;
  return m;
};
// Bodies that are never drawn. They only hide what lies behind them.
const SOLID = {
  attack: () => [box(1.75, 1.75, 1.75, [0, 0, 0])],
  block: () => [box(shapes.BLOCK.size, shapes.BLOCK.size, shapes.BLOCK.size, [0, shapes.BLOCK.y, 0], shapes.BLOCK.yaw)],
  bridge: () => [box(11.5, 0.16, 1.3, [0, -0.55, 0]), box(1, 1.5, 1.67, [5.05, -1.32, 0]), box(1, 1.5, 1.67, [-5.05, -1.32, 0])],
  ring: () => [box(1.35, 1.35, 1.35, [0, -0.75, 0], 0.62), ...Array.from({ length: 11 }, (_, k) => {
    const a = (k / 11) * Math.PI * 2 + 0.17;
    return box(0.62, 2, 0.26, [Math.cos(a) * 3.7, -0.75, Math.sin(a) * 3.7], Math.PI / 2 - a);
  })],
  chain: ({ blocks = [] }) => blocks.slice(0, 5).map((sealed, k) => (sealed ? box(shapes.CHAIN.size, shapes.CHAIN.size, shapes.CHAIN.size, shapes.CHAIN.at(k), 0.5) : null)).filter(Boolean),
  tree: () => {
    const T = shapes.TREE;
    const ball = (at) => { const m = new Mesh(new SphereGeometry(T.ball * 0.95, 18, 12), invisible()); m.position.set(...at); return m; };
    const disc = (at) => { const g = new Group(); const m = new Mesh(new CylinderGeometry(T.R * 0.96, T.R * 0.96, T.T * 0.9, 36), invisible()); m.rotation.x = Math.PI / 2; g.add(m); g.rotation.y = T.yaw; g.position.set(...at); return g; };
    return [...T.levels[0].map(disc), ...T.levels[1].map(ball), ...T.levels[2].map(ball), box(T.box, T.box, T.box, T.levels[3][0], 0.6)];
  },
};

export function mount(canvas) {
  const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
  let renderer;
  try { renderer = new WebGLRenderer({ canvas, antialias: false, alpha: true, powerPreference: 'high-performance' }); } catch { return null; }
  renderer.setClearColor(0x000000, 0);
  const small = Math.min(innerWidth, innerHeight) < 640;
  const N = small ? 60000 : 130000;
  let options = {};
  try { options = JSON.parse(canvas.dataset.options || '{}'); } catch { /* the plain shape */ }

  const sections = [...document.querySelectorAll('main section[data-shape]')];
  const picks = [...document.querySelectorAll('[data-pick]')];
  const order = ['dust', ...(sections.length ? sections.map((s) => s.dataset.shape) : [canvas.dataset.shape])];

  const cache = {};
  const cloud = (name) => (cache[name] ??= (() => {
    const c = shapes[name](N, options);
    return [new BufferAttribute(c.pos, 3), new BufferAttribute(c.nor, 3), new BufferAttribute(c.info, 4)];
  })());
  const geo = new BufferGeometry();
  const seed = new Float32Array(N * 4);
  for (let i = 0; i < seed.length; i++) seed[i] = Math.random();
  geo.setAttribute('seed', new BufferAttribute(seed, 4));
  geo.setDrawRange(0, N);
  const U = {
    uTime: { value: 0 }, uMix: { value: 0 }, uSplit: { value: 0 }, uSize: { value: 1 }, uGrain: { value: 1 }, uYawA: { value: 0 }, uYawB: { value: 0 },
    uTilt: { value: new Vector2() }, uPick: { value: 0 }, uLight: { value: { x: -0.48, y: 0.72, z: 0.5 } },
    uInk: { value: new Color('#12201d').convertLinearToSRGB() }, uGlass: { value: new Color('#0f7a63').convertLinearToSRGB() },
  };
  const points = new Points(geo, new ShaderMaterial({ vertexShader: vertex, fragmentShader: fragment, uniforms: U, transparent: true, depthWrite: false, blending: NormalBlending }));
  points.frustumCulled = false;
  points.renderOrder = 2;
  const group = new Group();
  group.add(points);
  const scene = new Scene();
  scene.add(group);
  const bodies = {};
  for (const name of new Set(order)) {
    bodies[name] = new Group();
    bodies[name].visible = false;
    (SOLID[name]?.(options) || []).forEach((m) => bodies[name].add(m));
    group.add(bodies[name]);
  }
  const camera = new PerspectiveCamera(30, 1, 0.1, 80);

  let bound = '';
  const bind = (a, b) => {
    if (bound === a + b) return;
    bound = a + b;
    const [p, n, i] = cloud(a);
    const [P, M, I] = cloud(b);
    geo.setAttribute('pA', p); geo.setAttribute('nA', n); geo.setAttribute('iA', i);
    geo.setAttribute('pB', P); geo.setAttribute('nB', M); geo.setAttribute('iB', I);
  };
  let W = 1;
  let H = 1;
  const resize = () => {
    W = canvas.clientWidth || 1;
    H = canvas.clientHeight || 1;
    const dpr = Math.min(Math.max(devicePixelRatio || 1, 1.5), 2);
    renderer.setPixelRatio(dpr);
    renderer.setSize(W, H, false);
    camera.aspect = W / H;
    camera.updateProjectionMatrix();
    U.uSize.value = Math.min(H, W * 1.1) * dpr * 0.032;
  };

  const last = order.length - 1;
  let at = 0;
  let goal = 1;
  let pick = 0;
  const read = () => {
    if (sections.length) {
      let k = 0;
      sections.forEach((s, i) => { if (s.getBoundingClientRect().top < innerHeight * 0.42) k = i; });
      goal = k + 1;
    }
    if (picks.length) {
      let k = 0;
      picks.forEach((s, i) => { if (s.getBoundingClientRect().top < innerHeight * 0.5) k = i; });
      pick = k;
    }
  };

  const tilt = { x: 0, y: 0 };
  if (!reduced && matchMedia('(pointer: fine)').matches) {
    addEventListener('pointermove', (e) => {
      const b = canvas.getBoundingClientRect();
      tilt.x = Math.max(-1, Math.min(1, (e.clientX - b.left - b.width / 2) / innerWidth)) * 0.7;
      tilt.y = Math.max(-1, Math.min(1, (e.clientY - b.top - b.height / 2) / innerHeight)) * 0.3;
    }, { passive: true });
  }

  let clock = 0;
  let split = Number(canvas.dataset.split ?? 0.05);
  const fixed = canvas.dataset.split !== undefined;
  const turn = (v, t) => v.yaw + (v.spin ? v.spin * t : (v.sway || 0) * Math.sin(t * 0.32));
  const draw = (dt) => {
    clock += dt;
    U.uTime.value = clock;
    if (reduced) at = goal;
    else at += Math.sign(goal - at) * Math.min(Math.abs(goal - at), dt * (at < 1 ? 0.62 : Math.max(0.9, Math.abs(goal - at) * 1.6)));
    const a = Math.max(0, Math.min(last - 1, Math.floor(at)));
    const m = at - a;
    const A = order[a];
    const B = order[a + 1];
    bind(A, B);
    U.uMix.value = m;
    const T = U.uTilt.value;
    T.x += (tilt.x + 0.12 * Math.sin(clock * 0.4) - T.x) * Math.min(1, dt * 3);
    T.y += (tilt.y - T.y) * Math.min(1, dt * 3);
    const own = (k) => turn(LOOK[k], clock) + (k === 'seal' ? 0 : T.x * 0.6);
    U.uYawA.value = own(A);
    U.uYawB.value = own(B);
    split += ((fixed ? Number(canvas.dataset.split) : 0.1 + 0.55 * Math.sin(clock * 0.32)) - split) * Math.min(1, dt * 1.6);
    U.uSplit.value = split;
    U.uPick.value += (pick - U.uPick.value) * Math.min(1, dt * 5);
    for (const [k, g] of Object.entries(bodies)) { g.visible = (k === A && m < 0.02) || (k === B && m > 0.98); g.rotation.y = own(k); }
    const e = m * m * (3 - 2 * m);
    const mixv = (f) => LOOK[A][f] * (1 - e) + LOOK[B][f] * e;
    camera.position.set(0, mixv('up') + T.y * 2, (mixv('r') * 3.95) / Math.min(1, W / H));
    camera.lookAt(0, 0, 0);
    group.position.y = mixv('y');
    renderer.render(scene, camera);
  };

  let visible = true;
  let frame = 0;
  let then = 0;
  const loop = (now) => {
    frame = 0;
    const dt = Math.min(0.05, (now - then) / 1000 || 0.016);
    then = now;
    draw(dt);
    if (visible && !document.hidden && !reduced) frame = requestAnimationFrame(loop);
  };
  const wake = () => { if (!frame) { then = performance.now(); frame = requestAnimationFrame(loop); } };
  new IntersectionObserver(([x]) => { visible = x.isIntersecting; if (visible) wake(); }).observe(canvas);
  new ResizeObserver(() => { resize(); wake(); }).observe(canvas);
  addEventListener('scroll', () => { read(); if (reduced) wake(); }, { passive: true });
  document.addEventListener('visibilitychange', wake);
  resize();
  read();
  if (reduced) at = goal;
  wake();
  return {
    // Take new options, for example a longer chain, and gather again.
    change(next) {
      options = { ...options, ...next };
      for (const k of Object.keys(cache)) if (k !== 'dust') delete cache[k];
      const name = order[1];
      bodies[name].clear();
      (SOLID[name]?.(options) || []).forEach((m) => bodies[name].add(m));
      bound = '';
      at = Math.min(at, 0.35);
      wake();
    },
  };
}
