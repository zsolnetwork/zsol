# The wallet in the browser

The wallet of the web page as WebAssembly: key, block scan, proof. It runs in a worker of the visitor's browser. `js/` holds the page's side,
which the site copies to `web/client`; `./build.sh` writes the two modules that the site serves from `web/public`.

It asks for `GET /api/v1/head`, `GET /api/v1/raw/N` for every block, and sends `POST /api/v1/submit` with a finished payment. Blocks are
taken as the validators accepted them: the browser checks how they link and what they contain, not their proofs again.

    node test/chromium.mjs DAEMON_URL [one]     two wallets, real proofs, and a search of all that was sent; SELFTEST=1 adds the arithmetic test
