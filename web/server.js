import { existsSync } from 'node:fs';
import express from 'express';
import { config } from './src/config.js';
import { loadAssets } from './src/assets.js';
import { api } from './src/api.js';
import { pages, notFound, failure } from './src/pages.js';
import { minePage } from './src/mine.js';
import { details } from './src/coin.js';
import { limiter } from './src/visitor.js';

// mining: what createMining() in mining/src/index.js returns. Without it the site has no mining page.
// fees: what feeVault() in fees/src/index.js returns. extend: gets the app before the public pages are added.
export async function createApp({ mining, fees, extend } = {}) {
  const app = express();
  app.disable('x-powered-by');
  app.disable('etag');
  app.set('trust proxy', config.trustProxy);
  app.use((req, res, next) => {
    res.set({
      'cache-control': 'no-store, no-transform',
      'content-security-policy':
        "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; img-src 'self' data:; style-src 'self' 'unsafe-inline'; connect-src 'self'; object-src 'none'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'",
      'referrer-policy': 'no-referrer',
      'x-content-type-options': 'nosniff',
      'x-frame-options': 'DENY',
      'permissions-policy': 'camera=(), microphone=(), geolocation=(), payment=(), usb=(), serial=(), hid=()',
      // Every page is cut off from other windows. The two pages that make proofs also get the embedder rule, which threads in the
      // browser need. The others go without it, because it stops frames that some Solana wallets put into a page.
      'cross-origin-opener-policy': 'same-origin',
      'cross-origin-resource-policy': 'same-origin',
    });
    if (/^\/(wallet\/?)?$|^\/assets\//.test(req.path)) res.set('cross-origin-embedder-policy', 'require-corp');
    if (req.secure) res.set('strict-transport-security', 'max-age=31536000; includeSubDomains');
    next();
  });
  const assets = await loadAssets();
  app.get('/assets/:name', assets);
  app.get('/token.png', (req, res, next) => { res.set('cross-origin-resource-policy', 'cross-origin'); req.params.name = 'token.png'; assets(req, res, next); });
  app.get('/token.json', (req, res) => res.set({ 'access-control-allow-origin': '*', 'cross-origin-resource-policy': 'cross-origin' }).json(details()));
  config.fees = fees ?? null;
  await extend?.(app);
  if (mining) {
    config.mining = true;
    app.use(mining.router);
    app.get('/mine', limiter(config.pagesPerMinute, { page: true }), minePage(mining));
  }
  app.use('/api', api());
  app.use(limiter(config.pagesPerMinute, { page: true }), pages());
  app.use((req, res) => res.status(404).type('html').send(notFound(req.path)));
  // Errors are reported by path only. Bodies can hold a wallet key and never reach a log.
  app.use((err, req, res, _next) => {
    const status = err.status || err.statusCode || 500;
    if (status >= 500) console.error(`request failed: ${req.method} ${req.path}: ${err.name}`);
    if (req.path.startsWith('/api')) return res.status(status).json({ error: status === 413 ? 'That request is too large.' : 'The request could not be read.' });
    res.status(status).type('html').send(failure());
  });
  return app;
}

if (process.argv[1] && import.meta.url === new URL(`file://${process.argv[1]}`).href) {
  // The site stays up when mining cannot start, for example while storage is away.
  let mining;
  if (process.env.MINING !== '0') {
    try { const { createMining } = await import('../mining/src/index.js'); mining = await createMining(); } catch (e) { console.error(`mining did not start: ${e.message}`); }
  }
  const { feeVault } = await import('../fees/src/index.js');
  const fees = feeVault();
  // EXTENSION names a module in this folder that adds to the app, for whoever runs the service.
  let extend;
  const extension = process.env.EXTENSION && new URL(`../${process.env.EXTENSION}`, import.meta.url);
  if (extension && existsSync(extension)) extend = async (a) => { try { (await import(extension)).extend(a); } catch (e) { console.error(`the extension did not start: ${e.message}`); } };
  const app = await createApp({ mining, fees, extend });
  const srv = app.listen(config.port, '0.0.0.0', () => console.log(`${config.name} site on port ${config.port}`));
  mining?.run();
  fees.start();
  // A new release starts before the old one stops, so let open requests finish.
  for (const sig of ['SIGTERM', 'SIGINT']) process.on(sig, () => { mining?.stop(); Promise.allSettled([fees.stop(), new Promise((r) => { srv.close(r); })]).then(() => process.exit(0)); setTimeout(() => process.exit(0), 20_000).unref(); });
}
