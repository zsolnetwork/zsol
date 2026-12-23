// Point sets for the landing scenes. Each shape fills the same number of points so one can
// turn into the next. Per point: position, normal, and info = (kind, ink, a, b).
//   kind 0  solid surface, ink = extra darkness from engraving
//   kind 1  the large coin, ink = amount lettering, a = hash cells
//   kind 2  coins on the road, a = place in the stream, b = lane
//   kind 3  marks on the road surface, a = place in the stream
//   kind 4  loose dust, always light
//   kind 5  glass surface

const TAU = Math.PI * 2;

function rng(seed) {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

class Cloud {
  constructor(n, seed) {
    this.n = n;
    this.i = 0;
    this.r = rng(seed);
    this.pos = new Float32Array(n * 3);
    this.nor = new Float32Array(n * 3);
    this.info = new Float32Array(n * 4);
  }
  put(p, q, k = 0, ink = 0, a = 0, b = 0) {
    if (this.i >= this.n) return;
    // Solid surfaces turned away from the viewer are never drawn, so spend no grains on them.
    if (k === 0 && this.view && q[0] * this.view[0] + q[1] * this.view[1] + q[2] * this.view[2] < -0.3) return;
    const j = this.i++;
    this.pos.set(p, j * 3);
    this.nor.set(q, j * 3);
    this.info.set([k, ink, a, b], j * 4);
  }
  // Spend `share` of all points on a sampler.
  fill(share, sample) {
    const end = Math.min(this.i + Math.round(this.n * share), this.n);
    while (this.i < end) sample(this.r);
  }
  rest(sample) {
    while (this.i < this.n) sample(this.r);
  }
  // Shuffle so that neighbouring points in one shape spread over the next one.
  done() {
    for (let i = this.n - 1; i > 0; i--) {
      const j = Math.floor(this.r() * (i + 1));
      for (const [arr, w] of [[this.pos, 3], [this.nor, 3], [this.info, 4]]) {
        for (let c = 0; c < w; c++) {
          const t = arr[i * w + c];
          arr[i * w + c] = arr[j * w + c];
          arr[j * w + c] = t;
        }
      }
    }
    return this;
  }
}

const rotY = ([x, y, z], a) => [x * Math.cos(a) + z * Math.sin(a), y, -x * Math.sin(a) + z * Math.cos(a)];
const add = (p, o) => [p[0] + o[0], p[1] + o[1], p[2] + o[2]];

// One point on a coin whose axis is z. Returns [position, normal, edge].
function coinPoint(r, R, T) {
  const u = r();
  const a = r() * TAU;
  const c = Math.cos(a);
  const s = Math.sin(a);
  if (u < 0.6) {
    const side = u < 0.4 ? 1 : -1;
    const q = Math.sqrt(r()) * R * 0.96;
    const rim = q > R * 0.84;
    return [[c * q, s * q, side * (T / 2 + (rim ? 0.02 * R : 0))], [0, 0, side], q > R * 0.82 && q < R * 0.86 ? 1 : 0];
  }
  if (u < 0.72) {
    const side = r() < 0.65 ? 1 : -1;
    const k = r();
    return [
      [c * R * (0.96 + 0.04 * Math.sin((k * Math.PI) / 2)), s * R * (0.96 + 0.04 * Math.sin((k * Math.PI) / 2)), side * (T / 2 - 0.02 * R * k)],
      [c * 0.7, s * 0.7, side * 0.7], 0.35,
    ];
  }
  const mill = Math.sin(a * 84) * 0.55;
  const n = [c - s * mill, s + c * mill, 0];
  const l = Math.hypot(...n);
  return [[c * R, s * R, (r() - 0.5) * T], [n[0] / l, n[1] / l, 0], 0.1];
}

function boxPoint(r, [w, h, d]) {
  const ax = w * h;
  const ay = w * d;
  const az = h * d;
  let u = r() * (ax + ay + az);
  const s = r() < 0.5 ? -1 : 1;
  const p = [(r() - 0.5) * w, (r() - 0.5) * h, (r() - 0.5) * d];
  const near = (v, size) => Math.min(size / 2 - Math.abs(v)) < 0.022;
  if (u < ax) return [[p[0], p[1], (s * d) / 2], [0, 0, s], near(p[0], w) || near(p[1], h) ? 1 : 0];
  u -= ax;
  if (u < ay) return [[p[0], (s * h) / 2, p[2]], [0, s, 0], near(p[0], w) || near(p[2], d) ? 1 : 0];
  return [[(s * w) / 2, p[1], p[2]], [s, 0, 0], near(p[1], h) || near(p[2], d) ? 1 : 0];
}

function tubePoint(r, a, b, rad) {
  const d = [b[0] - a[0], b[1] - a[1], b[2] - a[2]];
  const L = Math.hypot(...d);
  const w = d.map((v) => v / L);
  const up = Math.abs(w[1]) > 0.9 ? [1, 0, 0] : [0, 1, 0];
  let e = [w[1] * up[2] - w[2] * up[1], w[2] * up[0] - w[0] * up[2], w[0] * up[1] - w[1] * up[0]];
  const el = Math.hypot(...e);
  e = e.map((v) => v / el);
  const f = [w[1] * e[2] - w[2] * e[1], w[2] * e[0] - w[0] * e[2], w[0] * e[1] - w[1] * e[0]];
  const t = r();
  const g = r() * TAU;
  const n = [0, 1, 2].map((i) => e[i] * Math.cos(g) + f[i] * Math.sin(g));
  return [[0, 1, 2].map((i) => a[i] + d[i] * t + n[i] * rad), n];
}

function spherePoint(r, R) {
  const z = r() * 2 - 1;
  const a = r() * TAU;
  const q = Math.sqrt(1 - z * z);
  const n = [q * Math.cos(a), q * Math.sin(a), z];
  return [n.map((v) => v * R), n];
}

// The amount as lettering: readable on the glass half of the coin.
function lettering() {
  const S = 512;
  const c = document.createElement('canvas');
  c.width = c.height = S;
  const g = c.getContext('2d', { willReadFrequently: true });
  g.fillStyle = '#fff';
  // The bar of the mark, on the clear half.
  g.fillRect(S * 0.272, S * 0.25, S * 0.096, S * 0.5);
  const d = g.getImageData(0, 0, S, S).data;
  return (x, y) => {
    const i = Math.floor((x * 0.5 + 0.5) * S);
    const j = Math.floor((0.5 - y * 0.5) * S);
    return i < 0 || j < 0 || i >= S || j >= S ? 0 : d[(j * S + i) * 4] / 255;
  };
}

// The sealed half carries a hash: rings of on and off cells.
function hashCells() {
  const r = rng(0x5eed);
  const rings = [];
  for (let k = 0; k < 7; k++) {
    const cells = 10 + k * 9;
    rings.push(Array.from({ length: cells }, () => (r() < 0.5 ? 1 : 0)));
  }
  return (x, y) => {
    const q = Math.hypot(x, y) / 0.8;
    if (q >= 1 || q < 0.12) return 0;
    const k = Math.min(6, Math.floor(((q - 0.12) / 0.88) * 7));
    const f = ((q - 0.12) / 0.88) * 7 - k;
    if (f < 0.12 || f > 0.88) return 0;
    const t = ((Math.atan2(y, x) / TAU + 1) % 1) * rings[k].length;
    return rings[k][Math.floor(t)];
  };
}

export const COIN = { R: 2.05, T: 0.5 };

export function road(n) {
  const c = new Cloud(n, 11);
  const text = lettering();
  const cells = hashCells();
  const { R, T } = COIN;
  c.fill(0.66, (r) => {
    // Extra weight on the front face, where the lettering needs fine grain.
    if (r() < 0.55) {
      const a = r() * TAU;
      const q = Math.sqrt(r()) * 0.83;
      const x = Math.cos(a) * q;
      const y = Math.sin(a) * q;
      c.put([x * R, y * R, T / 2], [0, 0, 1], 1, text(x, y), cells(x, y) || -0.75);
    } else {
      const [p, q, e] = coinPoint(r, R, T);
      c.put(p, q, 1, e, e);
    }
  });
  const coins = 26;
  c.fill(0.25, (r) => {
    const k = Math.floor(r() * coins);
    const [p, q, e] = coinPoint(r, 0.3, 0.09);
    c.put(p, q, 2, e, (k + 0.35 * Math.sin(k * 7.1)) / coins, [-1.9, 1.25, -3.1, 2.2][k % 4] + 0.25 * Math.sin(k * 3.3));
  });
  const streaks = 220;
  c.rest((r) => {
    const k = Math.floor(r() * streaks);
    const g = rng(k * 977 + 5);
    const lane = -4.4 + g() * 7.6;
    const at = g();
    const len = 0.012 + g() * 0.05;
    c.put([0, 0.004, (r() - 0.5) * 0.012], [0, 1, 0], 3, 0.2 + g() * 0.5, at + r() * len, lane);
  });
  return c.done();
}

export function curve(n) {
  const c = new Cloud(n, 23);
  const R = 1.95;
  const q = 0.82;
  c.rest((r) => {
    let u = r() * TAU;
    let v = r() * TAU;
    while (r() > (R + q * Math.cos(v)) / (R + q)) v = r() * TAU;
    const nrm = [Math.cos(u) * Math.cos(v), Math.sin(v), Math.sin(u) * Math.cos(v)];
    let p = [(R + q * Math.cos(v)) * Math.cos(u), q * Math.sin(v), (R + q * Math.cos(v)) * Math.sin(u)];
    // Lines of the group law, engraved.
    const lines = Math.abs(((u * 24) / TAU + (v * 3) / TAU) % 1) < 0.1 ? 0.55 : 0;
    // The right side comes apart into grains.
    const edge = p[0] + 0.55 * Math.sin(p[2] * 2.1 + p[1] * 3) - 0.15;
    if (edge > 0) {
      const k = Math.min(1, edge / 2.4);
      const fly = Math.pow(r(), 1 + 2.2 * (1 - k)) * k;
      if (r() < 0.25 + k * 0.75) {
        const [s] = spherePoint(r, 1);
        p = [p[0] + fly * (2.6 + 1.6 * s[0]), p[1] + fly * (0.9 + 1.7 * s[1]), p[2] + fly * 1.8 * s[2]];
        c.put(p, nrm, fly > 0.08 ? 4 : 0, fly > 0.08 ? 0.5 * (1 - fly) : lines);
        return;
      }
    }
    c.put(p, nrm, 0, lines);
  });
  return c.done();
}

export const TREE = {
  R: 0.7, T: 0.22, ball: 0.24, box: 1.0, yaw: -0.5,
  levels: [
    [-3.4, -1.7, 0, 1.7, 3.4].map((x) => [x, -1.75, 0]),
    [[-2.55, -0.35, 0], [0.85, -0.35, 0], [3.4, -0.35, 0]],
    [[-0.85, 0.75, 0], [3.4, 0.75, 0]],
    [[1.275, 1.9, 0]],
  ],
};

export function tree(n) {
  const c = new Cloud(n, 37);
  c.view = [0, 0.12, 0.99];
  const L = TREE.levels;
  const links = [
    [0, 0, 0], [0, 1, 0], [0, 2, 1], [0, 3, 1], [0, 4, 2],
    [1, 0, 0], [1, 1, 0], [1, 2, 1], [2, 0, 0], [2, 1, 0],
  ].map(([l, a, b]) => [L[l][a], L[l + 1][b]]);
  const place = (p, o, yaw) => add(rotY(p, yaw), o);
  c.fill(0.46, (r) => {
    const k = Math.floor(r() * 5);
    const [p, q, e] = coinPoint(r, TREE.R, TREE.T);
    const cell = q[2] === 1 && Math.hypot(p[0], p[1]) < TREE.R * 0.8 ? cellsFor(k)(p[0] / TREE.R, p[1] / TREE.R) || -0.7 : 0;
    c.put(place(p, L[0][k], TREE.yaw), rotY(q, TREE.yaw), 0, e ? e * 0.6 : cell);
  });
  c.fill(0.2, (r) => {
    const [a, b] = links[Math.floor(r() * links.length)];
    const [p, q] = tubePoint(r, a, b, 0.045);
    c.put(p, q, 0, 0.35);
  });
  c.fill(0.16, (r) => {
    const nodes = [...L[1], ...L[2]];
    const o = nodes[Math.floor(r() * nodes.length)];
    const [p, q] = spherePoint(r, TREE.ball);
    c.put(add(p, o), q, 0, 0.1);
  });
  c.rest((r) => {
    const [p, q, e] = boxPoint(r, [TREE.box, TREE.box, TREE.box]);
    c.put(place(p, L[3][0], 0.6), rotY(q, 0.6), 0, e * 0.8);
  });
  return c.done();
}
const cellCache = new Map();
function cellsFor(k) {
  if (!cellCache.has(k)) {
    const f = hashCells();
    const a = k * 1.3;
    cellCache.set(k, (x, y) => f(x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)));
  }
  return cellCache.get(k);
}

export const BLOCK = { size: 2.3, yaw: 0.62, y: -0.85 };

export function block(n) {
  const c = new Cloud(n, 53);
  c.view = [0, 0.29, 0.96];
  const { size, yaw, y } = BLOCK;
  c.fill(0.46, (r) => {
    const [p, q, e] = boxPoint(r, [size, size, size]);
    // A seal pressed into each upright face.
    const face = Math.abs(q[0]) > 0.5 ? [p[2], p[1]] : [p[0], p[1]];
    const flat = Math.abs(q[1]) < 0.5;
    const cell = flat && Math.hypot(...face) < size * 0.42 ? cellsFor(9)(face[0] / size * 1.9, face[1] / size * 1.9) || -0.7 : 0;
    c.put(add(rotY(p, yaw), [0, y, 0]), rotY(q, yaw), 0, e ? 0.8 : cell);
  });
  // Coins wind down into the top of the block, clear at first and sealed as they arrive.
  const count = 46;
  const spots = Array.from({ length: count }, (_, k) => {
    const t = k / (count - 1);
    const rad = 0.55 + 3.5 * Math.pow(t, 0.72);
    const a = 1.1 + 17.5 * Math.pow(t, 0.62);
    return { o: [Math.cos(a) * rad, y + size / 2 + 0.3 + 1.45 * t, Math.sin(a) * rad * 0.8], turn: a, s: 0.15 + 0.13 * t, clear: t > 0.36 };
  });
  const weight = spots.map((s) => s.s * s.s);
  const sum = weight.reduce((a, b) => a + b, 0);
  c.rest((r) => {
    let u = r() * sum;
    let k = 0;
    while (k < count - 1 && (u -= weight[k]) > 0) k++;
    const s = spots[k];
    const [p, q, e] = coinPoint(r, s.s, s.s * 0.3);
    const lean = 0.5;
    const turn = ([x, y1, z]) => rotY([x, y1 * Math.cos(lean) - z * Math.sin(lean), y1 * Math.sin(lean) + z * Math.cos(lean)], 0.5 * Math.sin(s.turn));
    c.put(add(turn(p), s.o), turn(q), s.clear ? 5 : 0, e * 0.6);
  });
  return c.done();
}

export function ring(n) {
  const c = new Cloud(n, 71);
  c.view = [0, 0.37, 0.93];
  const count = 11;
  const rad = 3.7;
  const at = (k) => (k / count) * TAU + 0.17;
  const base = -1.75;
  c.fill(0.5, (r) => {
    const k = Math.floor(r() * count);
    const a = at(k);
    const [p, q, e] = boxPoint(r, [0.62, 2.0, 0.26]);
    c.put(add(rotY(p, Math.PI / 2 - a), [Math.cos(a) * rad, base + 1.0, Math.sin(a) * rad]), rotY(q, Math.PI / 2 - a), 0, e * 0.6);
  });
  c.fill(0.2, (r) => {
    const k = Math.floor(r() * count);
    const a = at(k);
    const [p, q, e] = boxPoint(r, [0.36, 0.36, 0.36]);
    const yaw = 0.62 - a;
    c.put(add(rotY(p, yaw), [Math.cos(a) * rad, base + 2.42, Math.sin(a) * rad]), rotY(q, yaw), 0, e * 0.8 + 0.12);
  });
  c.fill(0.2, (r) => {
    const [p, q, e] = boxPoint(r, [1.35, 1.35, 1.35]);
    c.put(add(rotY(p, 0.62), [0, base + 1.0, 0]), rotY(q, 0.62), 0, e * 0.8);
  });
  c.rest((r) => {
    const a = at(Math.floor(r() * count));
    const t = 0.24 + r() * 0.68;
    const w = (r() - 0.5) * 0.03;
    c.put([Math.cos(a) * rad * t - Math.sin(a) * w, base, Math.sin(a) * rad * t + Math.cos(a) * w], [0, 1, 0], 4, 0.55);
  });
  return c.done();
}

export function bridge(n) {
  const c = new Cloud(n, 97);
  // The bridge is drawn turned by 0.42, so the viewer sits to one side of it.
  c.view = [0.41, 0.2, 0.89];
  const span = 4.6;
  const rise = 2.7;
  const base = -1.7;
  const arch = (t) => [(t * 2 - 1) * span, base + rise * (1 - Math.pow(t * 2 - 1, 2)), 0];
  const deck = -0.55;
  const D = 0.62;
  c.fill(0.26, (r) => {
    const t = r();
    const [p, q] = tubePoint(r, arch(t), arch(Math.min(1, t + 0.004)), 0.13);
    const side = r() < 0.5 ? -D : D;
    c.put([p[0], p[1], p[2] + side], q, 0, 0.05);
  });
  c.fill(0.24, (r) => {
    const [p, q, e] = boxPoint(r, [span * 2.5, 0.16, D * 2.1]);
    c.put(add(p, [0, deck, 0]), q, 0, e * 0.7);
  });
  c.fill(0.13, (r) => {
    const k = 1 + Math.floor(r() * 15);
    const p0 = arch(k / 16);
    const side = r() < 0.5 ? -D : D;
    if (Math.abs(p0[1] - deck) < 0.12) return;
    const [p, q] = tubePoint(r, [p0[0], deck, 0], p0, 0.028);
    c.put([p[0], p[1], p[2] + side], q, 0, 0.25);
  });
  c.fill(0.12, (r) => {
    const s = r() < 0.5 ? -1 : 1;
    const [p, q, e] = boxPoint(r, [1.0, 1.5, D * 2.7]);
    c.put(add(p, [s * (span + 0.45), base + 0.38, 0]), q, 0, e * 0.7);
  });
  const coins = 13;
  c.rest((r) => {
    const k = Math.floor(r() * coins);
    const x = -5.3 + (k + 0.5) * (10.6 / coins);
    const [p, q, e] = coinPoint(r, 0.34, 0.1);
    const yaw = -0.5;
    c.put(add(rotY(p, yaw), [x, deck + 0.44, 0]), rotY(q, yaw), x < 0 ? 5 : 0, e * 0.6);
  });
  return c.done();
}

// The scenes of the inner pages.

export function dust(n) {
  const c = new Cloud(n, 5);
  c.rest((r) => {
    const [p] = spherePoint(r, 1);
    const q = 1.6 + 4.2 * Math.pow(r(), 0.6);
    c.put([p[0] * q * 1.25, p[1] * q * 0.8, p[2] * q], [0, 1, 0], 4, 0.1 + 0.25 * r());
  });
  return c.done();
}

// A large sealed coin on its own.
export function seal(n) {
  const c = new Cloud(n, 13);
  const cells = hashCells();
  const text = lettering();
  const { R, T } = COIN;
  c.rest((r) => {
    if (r() < 0.6) {
      const a = r() * TAU;
      const q = Math.sqrt(r()) * 0.83;
      const x = Math.cos(a) * q;
      const y = Math.sin(a) * q;
      c.put([x * R, y * R, T / 2], [0, 0, 1], 1, text(x, y), cells(x, y) || -0.75);
    } else {
      const [p, q, e] = coinPoint(r, R, T);
      c.put(p, q, 1, e, e);
    }
  });
  return c.done();
}

// A key: the bow is clear, the blade is sealed.
export function key(n) {
  const c = new Cloud(n, 41);
  const tilt = 0.62;
  const turn = ([x, y, z]) => [x * Math.cos(tilt) - y * Math.sin(tilt), x * Math.sin(tilt) + y * Math.cos(tilt), z];
  c.fill(0.42, (r) => {
    const u = r() * TAU;
    const v = r() * TAU;
    const R = 1.12;
    const q = 0.3;
    const nrm = [Math.cos(u) * Math.cos(v), Math.sin(u) * Math.cos(v), Math.sin(v)];
    const p = [(R + q * Math.cos(v)) * Math.cos(u) + 1.9, (R + q * Math.cos(v)) * Math.sin(u), q * Math.sin(v)];
    c.put(turn(p), turn(nrm), 5, Math.abs(((u * 40) / TAU) % 1) < 0.12 ? 0.35 : 0);
  });
  c.fill(0.3, (r) => {
    const [p, q] = tubePoint(r, [0.62, 0, 0], [-3.1, 0, 0], 0.2);
    c.put(turn(p), turn(q), 0, Math.abs((p[0] * 5) % 1) < 0.1 ? 0.7 : 0);
  });
  const teeth = [[-2.85, 0.85], [-2.4, 0.55], [-1.95, 0.95], [-1.5, 0.45]];
  c.rest((r) => {
    const [x, h] = teeth[Math.floor(r() * teeth.length)];
    const [p, q, e] = boxPoint(r, [0.3, h, 0.24]);
    c.put(turn(add(p, [x, -0.15 - h / 2, 0])), turn(q), 0, e * 0.7);
  });
  return c.done();
}

// Recent blocks as a chain, newest in front. Sealed ones carry private payments.
export const CHAIN = { size: 1.15, step: [1.62, 0.34, -1.5], at: (k) => [-2.7 + 1.62 * k, -0.95 + 0.34 * k, 1.8 - 1.5 * k] };
export function chain(n, { blocks = [] } = {}) {
  const c = new Cloud(n, 61);
  const list = blocks.length ? blocks.slice(0, 5) : [1];
  const size = CHAIN.size;
  const weight = list.map((_, k) => 1 / (1 + 0.22 * k));
  const sum = weight.reduce((a, b) => a + b, 0);
  c.fill(list.length > 1 ? 0.9 : 1, (r) => {
    let u = r() * sum;
    let k = 0;
    while (k < list.length - 1 && (u -= weight[k]) > 0) k++;
    const [p, q, e] = boxPoint(r, [size, size, size]);
    const face = Math.abs(q[0]) > 0.5 ? [p[2], p[1]] : [p[0], p[1]];
    const flat = Math.abs(q[1]) < 0.5;
    const cell = flat && Math.hypot(...face) < size * 0.4 ? cellsFor(k)((face[0] / size) * 2, (face[1] / size) * 2) : 0;
    const o = CHAIN.at(k);
    c.put(add(rotY(p, 0.5), o), rotY(q, 0.5), list[k] ? 0 : 5, e ? 0.8 : list[k] ? cell || -0.7 : cell * 0.25);
  });
  c.rest((r) => {
    const k = Math.floor(r() * (list.length - 1));
    const [p, q] = tubePoint(r, CHAIN.at(k), CHAIN.at(k + 1), 0.05);
    c.put(p, q, 0, 0.5);
  });
  return c.done();
}

// A stack of papers. The one being read slides out and turns dark.
export function papers(n, { count = 7 } = {}) {
  const c = new Cloud(n, 83);
  const W = 2.9;
  const D = 3.7;
  const rows = Array.from({ length: count }, (_, k) => {
    const g = rng(k * 131 + 9);
    return Array.from({ length: 17 }, () => 0.45 + 0.5 * g());
  });
  c.rest((r) => {
    const k = Math.floor(r() * count);
    const y = 1.75 - (k * 3.5) / Math.max(1, count - 1);
    const yaw = 0.16 * Math.sin(k * 2.4);
    const [p, q, e] = boxPoint(r, [W, 0.09, D]);
    const row = Math.floor(((p[2] + D / 2) / D) * 20) - 2;
    const on = q[1] > 0.5 && row >= 0 && row < 17 && Math.abs(((((p[2] + D / 2) / D) * 20) % 1) - 0.5) < 0.17 && p[0] > -W * 0.4 && p[0] < -W * 0.4 + W * 0.8 * rows[k][row];
    c.put(add(rotY(p, yaw), [0, y, 0]), rotY(q, yaw), 6, e ? 0.75 : on ? 0.8 : -0.35, k);
  });
  return c.done();
}

// A sealed block under attack. Darts fly in, hit the faces and are thrown back.
export function attack(n) {
  const c = new Cloud(n, 101);
  const size = 1.75;
  c.fill(0.52, (r) => {
    const [p, q, e] = boxPoint(r, [size, size, size]);
    const face = Math.abs(q[0]) > 0.5 ? [p[2], p[1]] : Math.abs(q[1]) > 0.5 ? [p[0], p[2]] : [p[0], p[1]];
    const cell = Math.hypot(...face) < size * 0.42 ? cellsFor(9)((face[0] / size) * 1.9, (face[1] / size) * 1.9) || -0.7 : 0;
    c.put(p, q, 0, e ? 0.8 : cell);
  });
  const count = 34;
  c.rest((r) => {
    const k = Math.floor(r() * count);
    const z = 1 - (2 * (k + 0.5)) / count;
    const a = k * 2.39996;
    const w = Math.sqrt(1 - z * z);
    const d = [w * Math.cos(a), z, w * Math.sin(a)];
    const reach = (size / 2) / Math.max(Math.abs(d[0]), Math.abs(d[1]), Math.abs(d[2]));
    const near = reach + 0.06;
    const t = r();
    const rad = t < 0.3 ? 0.15 * (t / 0.3) : 0.05;
    const from = d.map((v) => v * (near + 1.0 * t));
    const [p, q] = tubePoint(r, from, d.map((v, i) => from[i] + v * 0.01), rad);
    c.put(p, q, 7, 0.15, (k * 0.618) % 1);
  });
  return c.done();
}

// The whole supply as one thick coin, with the miners' fifth drawn out of it. The lines on it are its three periods.
export function supply(n) {
  const c = new Cloud(n, 137);
  c.view = [0, 0, 1];
  const R = 2.35;
  const H = 0.95;
  const part = TAU * 0.2;
  const mid = 0.5;
  const turn = ([x, y, z]) => {
    const [ca, sa, cb, sb] = [Math.cos(-0.92), Math.sin(-0.92), Math.cos(-0.3), Math.sin(-0.3)];
    const [y1, z1] = [y * ca - z * sa, y * sa + z * ca];
    return [x * cb + z1 * sb, y1, -x * sb + z1 * cb];
  };
  const slice = (from, size, out, kind) => (r) => {
    const pull = [Math.cos(mid) * out, Math.sin(mid) * out, out * 0.35];
    const t = r();
    let p;
    let q;
    let ink = 0;
    const a = from + r() * size;
    if (t < 0.56) {
      const s = Math.sqrt(r()) * R;
      p = [Math.cos(a) * s, Math.sin(a) * s, H / 2];
      q = [0, 0, 1];
      const at = (a - from) / size;
      if (s > R * 0.93 && s < R * 0.955) ink = 0.7;
      if (kind === 5 && (Math.abs(at - 4 / 7) < 0.022 || Math.abs(at - 6 / 7) < 0.022)) ink = 0.8;
    } else if (t < 0.86) {
      const z = (r() - 0.5) * H;
      p = [Math.cos(a) * R, Math.sin(a) * R, z];
      q = [Math.cos(a), Math.sin(a), 0];
      ink = Math.abs((a * 60) / TAU % 1) < 0.22 ? 0.55 : 0;
    } else {
      const end = r() < 0.5;
      const e = end ? from + size : from;
      const s = r() * R;
      p = [Math.cos(e) * s, Math.sin(e) * s, (r() - 0.5) * H];
      q = end ? [-Math.sin(e), Math.cos(e), 0] : [Math.sin(e), -Math.cos(e), 0];
      ink = 0.25;
    }
    c.put(turn([p[0] + pull[0], p[1] + pull[1], p[2] + pull[2]]), turn(q), kind, ink);
  };
  c.fill(0.3, slice(mid - part / 2, part, 0.75, 5));
  c.rest(slice(mid + part / 2, TAU - part, 0, 0));
  return c.done();
}
