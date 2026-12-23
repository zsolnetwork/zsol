// Browser files are bundled once in memory at start: no build step to run, nothing to commit.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { gzipSync } from 'node:zlib';
import { build } from 'esbuild';
import { config } from './config.js';

const here = path.join(config.repoRoot, 'web');
const TYPES = { '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml', '.png': 'image/png', '.wasm': 'application/wasm', '.woff2': 'font/woff2' };

const files = new Map();
/** The address of a file with its version in it, so a browser or a cache in between never keeps an old one after an update. */
export const asset = (name) => `/assets/${name}${files.has(name) ? `?v=${files.get(name).v}` : ''}`;

export async function loadAssets() {
  const put = (name, body) => {
    const buf = Buffer.from(body);
    const type = TYPES[path.extname(name)];
    files.set(name, {
      buf, type,
      gz: /^(font|image\/png)/.test(type) ? null : gzipSync(buf, { level: 9 }),
      v: createHash('sha256').update(buf).digest('hex').slice(0, 20),
    });
  };
  // The prover's files are fetched by scripts, so their addresses carry one mark for all that goes into them.
  const own = ['client/prover-worker.js', 'client/prover-thread.js', 'client/wasi.js', 'public/prover.wasm', 'public/prover-one.wasm'];
  const mark = own.reduce((h, n) => h.update(fs.readFileSync(path.join(here, n))), createHash('sha256')).digest('hex').slice(0, 16);
  const out = await build({
    define: { PROVER_MARK: JSON.stringify(mark) },
    entryPoints: ['site', 'landing', 'inner', 'explorer', 'wallet', 'bridge', 'mine', 'prover-worker', 'prover-thread'].map((n) => path.join(here, 'client', `${n}.js`)),
    bundle: true, splitting: true, format: 'esm', minify: true, write: false, target: 'es2022',
    outdir: path.join(here, 'assets'), legalComments: 'inline', absWorkingDir: config.repoRoot, logLevel: 'silent',
  });
  for (const f of out.outputFiles) put(path.basename(f.path), f.contents);
  put('site.css', fs.readFileSync(path.join(here, 'public/site.css')));
  put('token.png', fs.readFileSync(path.join(here, 'public/token.png')));
  // The wallet's own program, with threads and without. Built by pool/browser/build.sh.
  for (const n of ['prover.wasm', 'prover-one.wasm']) put(n, fs.readFileSync(path.join(here, 'public', n)));
  put('mark.svg', fs.readFileSync(path.join(here, 'public/mark.svg')));
  const fonts = path.join(config.repoRoot, 'node_modules/@fontsource-variable/inter/files');
  put('inter.woff2', fs.readFileSync(path.join(fonts, 'inter-latin-opsz-normal.woff2')));
  put('inter-italic.woff2', fs.readFileSync(path.join(fonts, 'inter-latin-opsz-italic.woff2')));

  return (req, res, next) => {
    const f = files.get(req.params.name);
    if (!f) return next();
    // While two versions of the site overlap, one may be asked for a file of the other. That answer must not be kept.
    const etag = `"${f.v}"`;
    const keep = req.query.v === undefined ? 'public, max-age=0, must-revalidate' : req.query.v === f.v ? 'public, max-age=31536000, immutable' : 'no-store';
    res.set({ 'content-type': f.type, 'cache-control': keep, etag, vary: 'accept-encoding' });
    if (req.headers['if-none-match'] === etag) return res.status(304).end();
    if (f.gz && /\bgzip\b/.test(req.headers['accept-encoding'] || '')) return res.set('content-encoding', 'gzip').end(f.gz);
    res.end(f.buf);
  };
}
