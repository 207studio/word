# PAL ABI v1

The [dashboard](../../examples/pal-dashboard/crates/pal-dashboard/src/lib.word) is a library. Its only application export is `pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64`. The host owns the event loop, a single surface per instance, assets and all external I/O. A step borrows one aligned, little-endian page for the duration of the call.

## Build and inspect

Run these commands from the repository root with the checkout's `wordc` on the path.

```bash
wordc ws verify std/word-pal --no-cache --jobs=1
wordc ws audit examples/pal-dashboard --target=wasm32 --format=agent
wordc ws build examples/pal-dashboard --target=wasm32 --release --format=agent -o /tmp/dashboard.wasm
wordc ws build examples/pal-dashboard --target=macos-arm64 --linker=none --release --format=agent -o /tmp/dashboard.o
wordc test std/word-pal --filter=test_pal_
```

The library package declares its app identity, assets and requested services in [Word.toml](../../examples/pal-dashboard/crates/pal-dashboard/Word.toml). `abi` is the integer 1. `app` matches the package name. Each font or asset is a unique positive `slot:name` in its own registry. Font slots end at 32767. Service names are `timer`, `read`, `write`, `net`, `clipboard`, `image` and `window`. An empty list requests no services.

The CLI discovers the two official kit packages in the compiler checkout. A PAL graph cannot shadow those packages or grant them sealed effects. The build report attaches `pal` metadata to the artifact digest. Give the host that artifact's verified grant mask, the deployment allowance, the registered slots and the capability IDs for that instance. The host must validate every batch before dispatch, including bytes written directly by the app. An effect budget by itself cannot authorize an operation.

## Page and lifecycle

[PalSchemaV1](../../crates/word-c-abi/src/pal.rs) defines the fields, record sizes, capacities and numeric tags. The [generated manifest](bindings/golden.json) lists every byte offset. Names ending in `_BASE` and slots prefixed by `H_` are **i64 indices**. Pool offsets and lengths are **bytes** relative to their own pool. Parse 64-bit JSON integers losslessly.

1. Start with a zeroed page, sequence 1 and phase `INIT`. Supply a positive instance, surface and state schema. Set the current geometry, insets, time and actual grants. Pass zero delta at initialization and resume.
2. Deliver events in arrival order. `FRAME` can repeat. After `SUSPEND`, resume or shut down. Only resume may replace a surface. The dashboard preserves card coordinates and its last request ID in three i64 words after initialization.
3. Accept state, drawing, window actions and requests together only after success and full validation. Return the previous successful state on the next call. A failed call keeps the same sequence and unconsumed input. Shutdown accepts no new requests.
4. Consume or copy output before page reuse. Service requests complete asynchronously through Timer or Completion events. A page holds 60 requests. Additional ordinary work while 60 jobs are outstanding receives a BUSY completion. Control requests can still cancel or close resources.

The [reference host](../../crates/word-c-abi/src/pal/host.rs) implements those checks. `Policy::new` takes a state schema, deployable mask and host mask. Populate its capability and asset registries before constructing a `Host`. Use `prepare` to enqueue new input and pack pending results. On retry it restores the pending frame, so keep newly arriving input for a later call. If a terminal reservation fails, `reserve_terminals` can increase the budget before retrying. `step` invokes the synchronous adapter on a working copy and returns only an accepted page and dispatchable requests. Feed job results to `complete` or `fire`. A successful cancel already terminates both IDs. The actual file, network, clipboard, timer and renderer implementations belong to the platform host.

## Host adapters

- **C11** — Include [word_pal.h](bindings/word_pal.h) and initialize one `word_pal_instance_t` with `WORD_PAL_INSTANCE_INIT`. Pass `word_pal_step(&instance, instance.words, sizeof(instance.words))`. The busy flag lives outside the 65,536 wire bytes. The caller owns storage lifetime and exclusive access during input preparation and output consumption.
- **WASM32** — Instantiate with no imports. Use [word_pal.mjs](bindings/word_pal.mjs) with `instance.exports`. `view` obtains the reserved page at the immutable `word_pal_page_base` global. `get` and `set` use signed BigInt values. Call `step` synchronously and reacquire the view after every call or memory growth.

Run `hstn cargo run -p word-c-abi --example pal_bindings` to regenerate the C11, WORD, JavaScript and JSON bindings. Append `-- --check` to compare their bytes without changing files. The [four integration checks](../../bench/word3/README.md#stage-10-checks) use a separate fixture to verify fast and release output. The v1 Canvas and Metal demo keeps its own entrypoint and two drawing operations.
