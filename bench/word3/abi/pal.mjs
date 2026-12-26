import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { PAL, get, set, step, view } from "../../../std/word-pal/bindings/word_pal.mjs";

const [mode, input] = process.argv.slice(2);
const bytes = 65536;
const sentinel = 9007199254740993n;

function bindings() {
    assert.equal(PAL.PAGE_BYTES, bytes);
    const memory = new WebAssembly.Memory({initial: 2});
    const at = base => ({memory, word_pal_page_base: new WebAssembly.Global({value: "i32"}, base)});
    for (const base of [-8, 1, bytes + 8]) assert.throws(() => view(at(base)));
    const instance = at(bytes);
    const page = view(instance);
    assert.equal(page.byteOffset, bytes);
    assert.equal(page.byteLength, bytes);
    for (const i of [-1, 8192]) {
        assert.throws(() => get(page, i));
        assert.throws(() => set(page, i, 1n));
    }
    set(page, 8191, sentinel);
    assert.equal(page.getBigInt64(bytes - 8, true), sentinel);
    let calls = 0;
    instance.word_pal_v1_step = base => {
        assert.equal(base, bytes);
        assert.equal(++calls, 1);
        assert.throws(() => step(instance));
        memory.grow(1);
        return 0n;
    };
    assert.equal(step(instance), 0n);
    assert.equal(calls, 1);
    assert.equal(get(view(instance), 8191), sentinel);
}

function vector() {
    const fixture = JSON.parse(readFileSync(new URL("pal.json", import.meta.url), "utf8"),
        (_, value, context) => typeof value === "number" ? BigInt(context.source) : value);
    assert.equal(fixture.page_bytes, BigInt(bytes));
    const page = Buffer.alloc(bytes);
    for (const kind of ["input", "output"]) {
        for (const [index, words] of Object.entries(fixture[kind + "_words"])) {
            words.forEach((v, i) => page.writeBigInt64LE(v, (Number(index) + i) * 8));
        }
        if (kind === "output") page.write(fixture.text, 49152);
        writeFileSync(1, page);
    }
}

async function dashboard() {
    const module = await WebAssembly.compile(readFileSync(mode));
    assert.deepEqual(WebAssembly.Module.imports(module), []);
    const {exports: app} = await WebAssembly.instantiate(module);
    const {memory, word_pal_page_base: global} = app;
    assert(global instanceof WebAssembly.Global);
    const base = global.value;
    assert(Number.isInteger(base) && base >= 0 && base % 8 === 0);
    assert(base + bytes <= memory.buffer.byteLength);
    assert.throws(() => { global.value = base; });
    assert.equal(app.word_pal_v1_step.length, 1);
    const pages = readFileSync(input);
    assert.equal(pages.length % bytes, 0);
    const result = Buffer.alloc(bytes + 8);
    for (let offset = 0; offset < pages.length; offset += bytes) {
        const before = view(app);
        assert.equal(before.byteOffset, base);
        new Uint8Array(before.buffer, base, bytes).set(pages.subarray(offset, offset + bytes));
        if (offset === bytes || offset === 2 * bytes) memory.grow(1);
        const status = step(app);
        assert.equal(typeof status, "bigint");
        result.writeBigInt64LE(status);
        const after = view(app);
        assert.equal(after.byteOffset, base);
        result.set(new Uint8Array(after.buffer, base, bytes), 8);
        writeFileSync(1, result);
    }
}

if (mode === "bindings") bindings();
else if (mode === "vector") vector();
else await dashboard();
