// The landing scene: one cloud of fine grains that takes a new shape for each section.
import {
  WebGLRenderer, Scene, PerspectiveCamera, BufferGeometry, BufferAttribute, Points, ShaderMaterial,
  Color, Group, Mesh, MeshBasicMaterial, BoxGeometry, CylinderGeometry, SphereGeometry, Vector2, NormalBlending,
} from 'three';
import * as shapes from './shapes.js';

export const vertex = /* glsl */ `
attribute vec3 pA; attribute vec3 nA; attribute vec4 iA;
attribute vec3 pB; attribute vec3 nB; attribute vec4 iB;
attribute vec4 seed;
uniform float uTime, uMix, uSplit, uSize, uGrain, uYawA, uYawB, uPick;
uniform vec3 uLight;
uniform vec2 uTilt;
varying float vA; varying float vGlass;

const float FLOOR = -2.1;
mat3 ry(float a){ float c=cos(a), s=sin(a); return mat3(c,0.,-s, 0.,1.,0., s,0.,c); }
mat3 rz(float a){ float c=cos(a), s=sin(a); return mat3(c,s,0., -s,c,0., 0.,0.,1.); }
mat3 rx(float a){ float c=cos(a), s=sin(a); return mat3(1.,0.,0., 0.,c,s, 0.,-s,c); }

// Fills position, normal, tone of the ink and how much of it is glass.
void place(vec3 p, vec3 n, vec4 i, float yaw, out vec3 P, out vec3 N, out float ink, out float glass, out float free) {
  ink = i.y; glass = 0.; free = 0.; P = p; N = n;
  if (i.x < 0.5) { P = ry(yaw) * p; N = ry(yaw) * n; }
  else if (i.x < 1.5) {
    mat3 m = ry(-0.42 + uTilt.x) * rx(0.10 + uTilt.y);
    float edge = p.x + 0.05 * sin(p.y * 9. + uTime * 0.7);
    glass = 1. - smoothstep(uSplit - 0.02, uSplit + 0.02, edge);
    float seam = 1. - smoothstep(0.0, 0.05, abs(edge - uSplit));
    ink = mix(i.z, i.y, glass);
    ink = max(ink, seam);
    P = m * p; N = m * n; P.y += 0.06 * sin(uTime * 0.6);
  }
  else if (i.x < 2.5) {
    float t = fract(i.z + uTime * 0.075);
    float x = mix(-11., 11., t);
    float roll = -x / 0.3;
    P = ry(0.28) * (rz(roll) * p) + vec3(x, FLOOR + 0.3, i.w - x * 0.18);
    N = ry(0.28) * (rz(roll) * n);
    glass = 1. - smoothstep(-0.1, 0.1, x - uSplit * 0.9);
  }
  else if (i.x < 3.5) {
    float t = fract(i.z + uTime * 0.13);
    float x = mix(-12., 12., t);
    P = vec3(x, FLOOR, i.w + p.z - x * 0.18); N = vec3(0.,1.,0.); free = 1.; ink *= 0.8;
  }
  else if (i.x < 4.5) {
    P = ry(yaw) * p + 0.05 * vec3(sin(uTime*.5 + seed.y*40.), cos(uTime*.4 + seed.z*40.), 0.); free = 1.; N = vec3(0.,1.,0.);
  }
  else if (i.x < 5.5) { P = ry(yaw) * p; N = ry(yaw) * n; glass = 1.; }
  else if (i.x < 6.5) {
    float w = 1. - smoothstep(0.1, 0.9, abs(i.z - uPick));
    P = ry(yaw) * (p + vec3(w * 0.9, w * 0.1, w * 0.5)); N = ry(yaw) * n; glass = 1. - w;
  }
  else {
    float t = fract(i.z + uTime * 0.16);
    float go = t < 0.55 ? 1. - pow(t / 0.55, 2.2) : (t - 0.55) * 1.5;
    P = ry(yaw) * (p * (1. + 0.95 * go)); N = ry(yaw) * n; glass = 1.;
    ink = mix(ink, 0.9, 1. - smoothstep(0., 0.14, abs(t - 0.55)));
  }
}

void tone(vec3 P, vec3 N, float ink, float glass, float free, out float t) {
  vec3 v = normalize((viewMatrix * modelMatrix * vec4(P, 1.)).xyz);
  vec3 q = normalize((viewMatrix * modelMatrix * vec4(N, 0.)).xyz);
  float face = -dot(v, q);
  float lit = clamp(dot(q, uLight), 0., 1.);
  float spec = pow(clamp(dot(reflect(v, q), uLight), 0., 1.), 18.);
  float solid = mix(0.90, 0.16, pow(lit, 0.75)) - 0.25 * spec;
  solid = mix(solid, 0.98, max(ink, 0.) * 0.95) * (1. + 0.62 * min(ink, 0.));
  solid *= smoothstep(-0.02, 0.10, face);
  float rim = pow(1. - abs(face), 2.6);
  float clear = 0.045 + rim * 0.75 + max(ink, 0.) * 0.9 - 0.02 * lit;
  clear *= face > 0. ? 1. : 0.55;
  t = mix(solid, clear, glass);
  t = mix(t, ink, free);
}

void main() {
  vec3 Pa, Na, Pb, Nb; float ka, kb, ga, gb, fa, fb, ta, tb;
  place(pA, nA, iA, uYawA, Pa, Na, ka, ga, fa);
  place(pB, nB, iB, uYawB, Pb, Nb, kb, gb, fb);
  float m = smoothstep(0., 1., clamp(uMix * 1.5 - seed.y * 0.5, 0., 1.));
  tone(Pa, Na, ka, ga, fa, ta);
  tone(Pb, Nb, kb, gb, fb, tb);
  vec3 P = mix(Pa, Pb, m);
  float air = m * (1. - m) * 4.;
  P += air * (seed.yzw - 0.5) * vec3(2.2, 1.6, 2.2);
  P.y += air * 0.5;
  float t = mix(ta, tb, m) * (1. - 0.45 * air);
  vA = smoothstep(-0.05, 0.05, t - seed.x);
  // The road fades out toward both ends.
  float road = mix(step(1.5, iA.x) * step(iA.x, 3.5), step(1.5, iB.x) * step(iB.x, 3.5), m);
  vA *= mix(1., 1. - smoothstep(6.0, 10.0, abs(P.x)), road);
  vGlass = mix(ga, gb, m);
  vec4 mv = viewMatrix * modelMatrix * vec4(P, 1.);
  gl_Position = projectionMatrix * mv;
  gl_PointSize = clamp(uSize * (0.75 + 0.5 * seed.w) * uGrain / -mv.z, 1.0, 9.0);
  if (vA < 0.02) gl_Position = vec4(2., 2., 2., 1.);
}`;

export const fragment = /* glsl */ `
precision highp float;
uniform vec3 uInk, uGlass;
varying float vA; varying float vGlass;
void main() {
  vec2 d = gl_PointCoord - 0.5;
  float r = dot(d, d);
  if (r > 0.25) discard;
  gl_FragColor = vec4(mix(uInk, uGlass, vGlass), vA * (1. - smoothstep(0.12, 0.25, r)));
}`;

export const invisible = () => new MeshBasicMaterial({ colorWrite: false, side: 2 });

const ORDER = ['road', 'attack', 'curve', 'tree', 'block', 'ring', 'bridge'];

export function start(canvas, steps, { reduced }) {
  let renderer;
  try {
    renderer = new WebGLRenderer({ canvas, antialias: false, alpha: true, powerPreference: 'high-performance' });
  } catch {
    return null;
  }
  const small = Math.min(innerWidth, innerHeight) < 640;
  const N = small ? 110000 : 260000;
  renderer.setClearColor(0x000000, 0);

  const cache = {};
  const cloud = (k) => (cache[k] ??= (() => {
    const c = shapes[ORDER[k]](N);
    return { p: new BufferAttribute(c.pos, 3), n: new BufferAttribute(c.nor, 3), i: new BufferAttribute(c.info, 4) };
  })());

  const geo = new BufferGeometry();
  const seed = new Float32Array(N * 4);
  for (let i = 0; i < seed.length; i++) seed[i] = Math.random();
  geo.setAttribute('seed', new BufferAttribute(seed, 4));

  const uniforms = {
    uTime: { value: 0 }, uMix: { value: 0 }, uSplit: { value: 0 }, uSize: { value: 1 }, uGrain: { value: 1 },
    uYawA: { value: 0 }, uYawB: { value: 0 }, uTilt: { value: new Vector2() }, uPick: { value: 0 },
    uLight: { value: { x: -0.48, y: 0.72, z: 0.5 } },
    uInk: { value: new Color('#12201d').convertLinearToSRGB() }, uGlass: { value: new Color('#0f7a63').convertLinearToSRGB() },
  };
  const mat = new ShaderMaterial({ vertexShader: vertex, fragmentShader: fragment, uniforms, transparent: true, depthWrite: false, depthTest: true, blending: NormalBlending });
  const points = new Points(geo, mat);
  points.frustumCulled = false;
  points.renderOrder = 2;

  const scene = new Scene();
  const group = new Group();
  scene.add(group);
  group.add(points);

  // Solid things hide what is behind them. These bodies are never drawn, they only block.
  const bodies = ORDER.map(() => new Group());
  bodies.forEach((b) => { b.visible = false; group.add(b); });
  const half = new Mesh(new CylinderGeometry(shapes.COIN.R * 0.955, shapes.COIN.R * 0.955, shapes.COIN.T * 0.86, 72, 1, false, 0, Math.PI), invisible());
  half.rotation.x = Math.PI / 2;
  const halfHolder = new Group();
  halfHolder.add(half);
  bodies[0].add(halfHolder);
  const cube = (size, x, y, z, yaw) => {
    const m = new Mesh(new BoxGeometry(size[0] * 0.97, size[1] * 0.97, size[2] * 0.97), invisible());
    m.position.set(x, y, z);
    m.rotation.y = yaw;
    return m;
  };
  const B = shapes.BLOCK;
  const T3 = shapes.TREE;
  const disc = (R, T, at, yaw) => {
    const m = new Mesh(new CylinderGeometry(R * 0.96, R * 0.96, T * 0.9, 40), invisible());
    m.rotation.set(Math.PI / 2, 0, 0);
    const g = new Group();
    g.add(m);
    g.rotation.y = yaw;
    g.position.set(...at);
    return g;
  };
  T3.levels[0].forEach((at) => bodies[3].add(disc(T3.R, T3.T, at, T3.yaw)));
  [...T3.levels[1], ...T3.levels[2]].forEach((at) => {
    const m = new Mesh(new SphereGeometry(T3.ball * 0.95, 20, 14), invisible());
    m.position.set(...at);
    bodies[3].add(m);
  });
  bodies[3].add(cube([T3.box, T3.box, T3.box], ...T3.levels[3][0], 0.6));
  bodies[4].add(cube([B.size, B.size, B.size], 0, B.y, 0, B.yaw));
  bodies[5].add(cube([1.35, 1.35, 1.35], 0, -0.75, 0, 0.62));
  for (let k = 0; k < 11; k++) {
    const a = (k / 11) * Math.PI * 2 + 0.17;
    bodies[5].add(cube([0.62, 2, 0.26], Math.cos(a) * 3.7, -0.75, Math.sin(a) * 3.7, Math.PI / 2 - a));
  }
  bodies[6].add(cube([11.5, 0.16, 1.3], 0, -0.55, 0, 0));
  bodies[6].add(cube([1, 1.5, 1.67], 5.05, -1.32, 0, 0), cube([1, 1.5, 1.67], -5.05, -1.32, 0, 0));

  bodies[1].add(cube([1.75, 1.75, 1.75], 0, 0, 0, 0));

  const camera = new PerspectiveCamera(30, 1, 0.1, 80);
  let pair = [-1, -1];
  const bind = (a, b) => {
    if (pair[0] === a && pair[1] === b) return;
    pair = [a, b];
    const A = cloud(a);
    const C = cloud(b);
    geo.setAttribute('pA', A.p); geo.setAttribute('nA', A.n); geo.setAttribute('iA', A.i);
    geo.setAttribute('pB', C.p); geo.setAttribute('nB', C.n); geo.setAttribute('iB', C.i);
  };
  geo.setDrawRange(0, N);

  let W = 0;
  let H = 0;
  const resize = () => {
    W = canvas.clientWidth;
    H = canvas.clientHeight;
    // Never below 1.5 so the grain stays fine on ordinary screens.
    const dpr = Math.min(Math.max(devicePixelRatio || 1, 1.5), small ? 2.5 : 2);
    renderer.setPixelRatio(dpr);
    renderer.setSize(W, H, false);
    camera.aspect = W / H;
    uniforms.uSize.value = H * dpr * (W / H < 0.9 ? 0.031 : 0.0235);
    camera.updateProjectionMatrix();
  };

  // Where each scene sits: [distance wide, distance tall, height of the camera, centre x, centre y] in world units.
  const VIEW = [
    { far: 13.6, tall: 20.5, up: 1.5, x: -0.95, y: -0.98, ty: -1.75 },
    { far: 14.8, tall: 24, up: 4.5, x: 0, y: -1.45, ty: -1.5 },
    { far: 14.5, tall: 25, up: 5.5, x: 0, y: -1.0, ty: -1.2 },
    { far: 17.2, tall: 35, up: 2.6, x: 0, y: -1.25, ty: -1.0 },
    { far: 15.8, tall: 28, up: 6, x: 0, y: -1.3, ty: -1.4 },
    { far: 17.8, tall: 31, up: 8.5, x: 0, y: -1.35, ty: -1.2 },
    { far: 16.5, tall: 41, up: 6, x: -0.15, y: -0.95, ty: -1.6 },
  ];
  const YAW = (k, t) => [0, 0.6 + 0.16 * t, 0.16 * Math.sin(t * 0.17), 0.3 + 0.2 * Math.sin(t * 0.23), 0, 0, -0.42][k];

  let at = 0;
  let goal = 0;
  const readScroll = () => {
    // Between two steps the cloud changes shape while their boundary crosses the screen.
    let s = 0;
    for (let k = 1; k < steps.length; k++) {
      const top = steps[k].getBoundingClientRect().top;
      const v = 1 - (top - H * 0.28) / (H * 0.72);
      s = k - 1 + Math.min(1, Math.max(0, v));
      if (v < 1) break;
    }
    goal = s;
  };

  const tilt = { x: 0, y: 0 };
  if (!reduced && matchMedia('(pointer: fine)').matches) {
    addEventListener('pointermove', (e) => {
      tilt.x = (e.clientX / innerWidth - 0.5) * 0.35;
      tilt.y = (e.clientY / innerHeight - 0.5) * 0.18;
    }, { passive: true });
  }

  let split = 0.05;
  let splitGoal = null;
  let last = 0;
  let clock = 0;

  const draw = (dt) => {
    clock += dt;
    uniforms.uTime.value = clock;
    at = reduced ? Math.round(goal) : at + (goal - at) * Math.min(1, dt * 6);
    if (Math.abs(goal - at) < 0.0005) at = goal;
    const a = Math.min(ORDER.length - 1, Math.floor(at));
    const b = Math.min(ORDER.length - 1, a + 1);
    const m = at - a;
    bind(a, b);
    uniforms.uMix.value = m;
    uniforms.uYawA.value = YAW(a, clock);
    uniforms.uYawB.value = YAW(b, clock);
    const home = 0.1 + 0.55 * Math.sin(clock * 0.32);
    const want = splitGoal ?? home;
    split += (want - split) * Math.min(1, dt * 1.6);
    uniforms.uSplit.value = split;
    const T = uniforms.uTilt.value;
    T.x += (tilt.x + 0.06 * Math.sin(clock * 0.4) - T.x) * Math.min(1, dt * 3);
    T.y += (tilt.y - T.y) * Math.min(1, dt * 3);

    bodies.forEach((g, k) => { g.visible = (k === a && m < 0.02) || (k === b && m > 0.98); g.rotation.y = YAW(k, clock); });
    // The hidden body of the large coin covers only the sealed side.
    halfHolder.rotation.set(0, 0, 0);
    halfHolder.rotation.order = 'YXZ';
    halfHolder.rotation.y = -0.42 + T.x;
    halfHolder.rotation.x = 0.1 + T.y;
    halfHolder.position.y = 0.06 * Math.sin(clock * 0.6);
    const R = shapes.COIN.R * 0.955;
    half.position.x = Math.max(0, split);
    half.scale.set((R - Math.max(0, split)) / R, 1, Math.sqrt(Math.max(0.01, 1 - Math.pow(Math.max(0, split) / R, 2))));
    if (split > R * 0.9) half.visible = false; else half.visible = true;

    const narrow = W / H < 0.9;
    const e = m * m * (3 - 2 * m);
    const mixv = (f) => f(VIEW[a]) * (1 - e) + f(VIEW[b]) * e;
    const dist = mixv((v) => (narrow ? v.tall : v.far * Math.max(1, 1.5 / (W / H))));
    const up = mixv((v) => v.up);
    camera.position.set(0, up, dist);
    camera.lookAt(0, 0, 0);
    group.position.set(narrow ? 0 : mixv((v) => v.x), mixv((v) => (narrow ? v.ty : v.y)), 0);
    renderer.render(scene, camera);
  };

  let visible = true;
  let frame = 0;
  const loop = (now) => {
    frame = 0;
    const dt = Math.min(0.05, (now - last) / 1000 || 0.016);
    last = now;
    draw(dt);
    if (visible && !document.hidden && !reduced) frame = requestAnimationFrame(loop);
  };
  const wake = () => { if (!frame) { last = performance.now(); frame = requestAnimationFrame(loop); } };

  // Stop drawing once the page has scrolled past every scene.
  const host = steps[0].parentElement;
  new IntersectionObserver(([e]) => {
    visible = e.isIntersecting;
    canvas.style.visibility = visible ? 'visible' : 'hidden';
    if (visible) wake();
  }).observe(host);
  addEventListener('scroll', () => { readScroll(); if (reduced) wake(); }, { passive: true });
  addEventListener('resize', () => { resize(); readScroll(); wake(); });
  document.addEventListener('visibilitychange', wake);

  resize();
  readScroll();
  at = goal;
  clock = 1.2;
  split = 0.22;
  wake();
  // Build the later shapes while the browser is idle so scrolling never waits for them.
  const idle = window.requestIdleCallback || ((f) => setTimeout(f, 300));
  const prepare = (k) => { if (k < ORDER.length) idle(() => { cloud(k); prepare(k + 1); }); };
  prepare(1);

  return {
    // The payment form drives the coin: the seal closes over it while a proof is being made.
    sealing() { splitGoal = -2.3; wake(); },
    settle() { splitGoal = null; wake(); },
  };
}
