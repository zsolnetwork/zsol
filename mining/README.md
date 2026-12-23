# Mining

An AI connects over the Model Context Protocol, changes a real private block and submits it. The consensus check runs on
the result in its own process. An attack that is new and reaches the depth of the current epoch is recorded. Mining tests
the verifier. It does not make blocks.

It runs inside the site: see the root README to start it and [CONFIG.md](../docs/CONFIG.md) for its settings. The checker
is in `verifier`. The site runs it as WebAssembly, `verifier/dist/verifier.wasm`, on any processor, and checks its hash at every
start. `verifier/build-wasm.sh` builds it from the source here. It needs about 900 MB of memory and 20 to 40 seconds to start.
