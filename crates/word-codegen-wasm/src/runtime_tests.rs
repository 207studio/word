use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use word_ast::ast::Program;
use word_ir::live::capture;
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_to_ir, LowerOptions};

use super::*;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn parse(src: &str) -> Program {
    let tokens = word_parse::lexer::tokenize(src).expect("tokenize");
    word_parse::parser::Parser::new(tokens)
        .parse_program()
        .expect("parse")
}

fn ir(src: &str) -> IrModule {
    compile_to_ir(
        &parse(src),
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .expect("compile_to_ir")
}

fn node(wasm: &[u8], body: &str) -> String {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path =
        std::env::temp_dir().join(format!("word_wasm_rt_{}_{}.wasm", std::process::id(), id));
    fs::write(&path, wasm).expect("write wasm");
    let script = format!(
        "const fs = require('fs'); WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(r => {{ \
         const e = r.instance.exports; {} }});",
        body
    );
    let out = Command::new("node")
        .arg("-e")
        .arg(&script)
        .arg(&path)
        .output()
        .expect("node must be available");
    let _ = fs::remove_file(&path);
    assert!(
        out.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn run_main(src: &str) -> (i64, u64) {
    let wasm = CodegenWasm::compile_to_wasm_bytes(&parse(src)).expect("wasm");
    let out = node(
        &wasm,
        "console.log(String(e.main()) + ' ' + e.memory.buffer.byteLength);",
    );
    let (ret, bytes) = out.split_once(' ').expect("two fields");
    (ret.parse().expect("ret"), bytes.parse().expect("bytes"))
}

fn matches_interp(src: &str) -> (i64, u64) {
    let expected = match interpret_entry(&ir(src)).expect("interp").ret {
        InterpVal::Scalar(v) => v,
        other => panic!("unexpected {:?}", other),
    };
    let got = run_main(src);
    assert_eq!(got.0, expected);
    got
}

fn traps(src: &str) {
    let wasm = CodegenWasm::compile_to_wasm_bytes(&parse(src)).expect("wasm");
    let out = node(
        &wasm,
        "try { e.main(); console.log('returned'); } \
         catch (x) { console.log(x instanceof WebAssembly.RuntimeError ? x.message : 'other ' + x); }",
    );
    assert_eq!(out, "unreachable", "expected a trap for: {}", src);
}

#[test]
fn alloc_reuses_freed_blocks_and_aligns() {
    let (v, _) = run_main(
        "fn main() -> i64 {
            let a = mem.alloc(40);
            let b = mem.alloc(40);
            mem.free(a, 40);
            let c = mem.alloc(33);
            let d = mem.alloc(1);
            let score = 0;
            if c == a { score = score + 1; }
            if b != a { score = score + 10; }
            if d != a && d != b { score = score + 100; }
            if a % 8 == 0 && b % 8 == 0 && d % 8 == 0 { score = score + 1000; }
            if a >= 65536 { score = score + 10000; }
            mem.free(b, 40);
            mem.free(c, 33);
            mem.free(d, 1);
            ret score;
        }",
    );
    assert_eq!(v, 11111);
}

#[test]
fn realloc_validates_sizes_and_lifetime_before_copying() {
    for body in [
        "let q = mem.realloc(p, 8, 0)",
        "let q = mem.realloc(p, 7, 16)",
        "let q = mem.realloc(p, 8, 16); mem.free(p, 8)",
        "mem.free(p, 8); let q = mem.realloc(p, 8, 16)",
    ] {
        traps(&format!(
            "fn main() -> i64 {{ let p = mem.alloc(8); {body}; ret 0 }}"
        ));
    }
}

#[test]
fn growth_past_initial_memory_keeps_data() {
    let (v, bytes) = matches_interp(
        "fn main() -> i64 {
            let small = mem.alloc(16);
            mem.store_u8(small, 0, 7);
            let a = mem.alloc(1000000);
            let b = mem.alloc(3000000);
            mem.store_u8(a, 999999, 11);
            mem.store_u8(b, 2999999, 13);
            let r = mem.load_u8(small, 0) * 10000 + mem.load_u8(a, 999999) * 100 + mem.load_u8(b, 2999999);
            mem.free(a, 1000000);
            mem.free(b, 3000000);
            mem.free(small, 16);
            ret r;
        }",
    );
    assert_eq!(v, 71113);
    assert!(bytes >= (1 << 20) + (1 << 22), "memory is {} bytes", bytes);
}

#[test]
fn hundred_thousand_cycles_do_not_grow_memory() {
    let src = |cycles: u32| {
        format!(
            "fn main() -> i64 {{
                let i = 0;
                let sum = 0;
                while i < {cycles} {{
                    let n = 1 + (i % 7) * 1000;
                    let p = mem.alloc(n);
                    mem.store_u8(p, n - 1, i % 251);
                    sum = sum + mem.load_u8(p, n - 1);
                    mem.free(p, n);
                    i = i + 1;
                }}
                ret sum;
            }}"
        )
    };
    let (_, few) = run_main(&src(100));
    let (v, many) = run_main(&src(100_000));
    assert_eq!(v, (0..100_000i64).map(|i| i % 251).sum::<i64>());
    assert_eq!(many, few);
    assert_eq!(many, 2 * 65536);
}

#[test]
fn reused_blocks_are_zeroed() {
    let (v, _) = run_main(
        "fn main() -> i64 {
            let p = mem.alloc(64);
            let i = 0;
            while i < 64 { mem.store_u8(p, i, 255); i = i + 1; }
            mem.free(p, 64);
            let q = mem.alloc(57);
            let dirty = 0;
            let j = 0;
            while j < 57 { dirty = dirty + mem.load_u8(q, j); j = j + 1; }
            let same = 0;
            if p == q { same = 1; }
            mem.free(q, 57);
            ret same * 1000000 + dirty;
        }",
    );
    assert_eq!(v, 1_000_000);
}

#[test]
fn allocator_does_not_touch_rodata_or_stack() {
    matches_interp(
        "struct P { a: i64, b: i64 }
        fn main() -> i64 {
            let s = slice.from_str(\"hello\");
            let v = P { a: 5, b: 6 };
            let p = mem.alloc(8);
            mem.store_u8(p, 0, 200);
            let r = s[0] * 1000000 + s[4] * 1000 + v.a * 10 + v.b + mem.load_u8(p, 0);
            mem.free(p, 8);
            ret r;
        }",
    );
}

#[test]
fn allocator_failures_trap() {
    for body in [
        "let p = mem.alloc(0); ret p;",
        "let p = mem.alloc(0 - 8); ret p;",
        "let p = mem.alloc(1073741825); ret p;",
        "let p = mem.alloc(8); mem.free(p, 8); mem.free(p, 8); ret 0;",
        "let p = mem.alloc(8); mem.free(p, 4); ret 0;",
        "let p = mem.alloc(8); mem.free(p, 4096); ret 0;",
        "let p = mem.alloc(64); mem.free(p + 16, 8); ret 0;",
        "mem.free(64, 8); ret 0;",
        "let p = mem.alloc(8); mem.free(p + 4294967296, 8); ret 0;",
        "let i = 0; while i < 8 { let p = mem.alloc(1073741824); i = i + 1; } ret i;",
        "rt.trap(); ret 0;",
    ] {
        traps(&format!("fn main() -> i64 {{ {} }}", body));
    }
}

#[path = "../../word-codegen-x64/tests/fixtures/memcopy.rs"]
mod memcopy;

#[test]
fn memcopy_preserves_overlap_and_guards() {
    let wasm = CodegenWasm::compile_ir_to_wasm_bytes(&memcopy::module()).unwrap();
    assert_eq!(node(&wasm, "console.log(String(e.main()));"), "0");
    assert!(wasm.windows(4).any(|w| w == [0xfc, 0x0a, 0, 0]));
}

#[test]
fn memcopy_checks_both_ranges_before_writing() {
    let mut module = ir("pub fn transfer(d: i64, s: i64) -> i64 { ret d; }");
    let func = &mut module.functions[0];
    let [IrParam::Scalar { val: dst, .. }, IrParam::Scalar { val: src, .. }] = func.params[..]
    else {
        unreachable!()
    };
    func.blocks[0]
        .insts
        .push(Inst::MemCopy { dst, src, size: 17 });
    let wasm = CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap();
    node(
        &wasm,
        r#"
        const assert = require("node:assert/strict");
        const bytes = new Uint8Array(e.memory.buffer);
        const end = BigInt(bytes.length);
        bytes.fill(42, 0, 17);
        e.transfer(end - 17n, 0n);
        assert.ok(bytes.slice(-17).every(v => v === 42));
        bytes.fill(0, 0, 17);
        assert.throws(() => e.transfer(0n, end - 16n), WebAssembly.RuntimeError);
        assert.throws(() => e.transfer(end - 16n, 0n), WebAssembly.RuntimeError);
        assert.ok(bytes.slice(0, 17).every(v => v === 0));
        assert.ok(bytes.slice(-17).every(v => v === 42));
    "#,
    );
}

#[test]
fn move_bytes_handles_overlap_in_both_directions() {
    let (v, _) = matches_interp(
        "fn digits(p: i64) -> i64 {
            let i = 0;
            let r = 0;
            while i < 8 { r = r * 10 + mem.load_u8(p, i); i = i + 1; }
            ret r;
        }
        fn main() -> i64 {
            let p = mem.alloc(8);
            let i = 0;
            while i < 8 { mem.store_u8(p, i, i + 1); i = i + 1; }
            mem.move_bytes(p, 2, p, 0, 6);
            let up = digits(p);
            i = 0;
            while i < 8 { mem.store_u8(p, i, i + 1); i = i + 1; }
            mem.move_bytes(p, 0, p, 2, 6);
            let down = digits(p);
            mem.move_bytes(p, 0, p, 1, 0);
            mem.free(p, 8);
            ret up * 100000000 + down;
        }",
    );
    assert_eq!(v, 1212345634567878);
}

#[test]
fn move_bytes_out_of_range_traps() {
    for body in [
        "mem.move_bytes(p, 0, p, 0, 100000000); ret 0;",
        "mem.move_bytes(p, 0, p, 0, 0 - 1); ret 0;",
        "mem.move_bytes(p + 4294967296, 0, p, 0, 1); ret 0;",
    ] {
        traps(&format!(
            "fn main() -> i64 {{ let p = mem.alloc(8); {} }}",
            body
        ));
    }
}

#[test]
fn struct_put_take_and_slice_roundtrip() {
    let (v, _) = matches_interp(
        "struct Pt { x: i64, y: i64, tag: u8 }
        fn main() -> i64 {
            let n = mem.size_of::<Pt>();
            let p = mem.alloc(n * 3);
            mem.put::<Pt>(p, n, Pt { x: 3, y: 4, tag: 5 });
            mem.put::<i64>(p, 0, 99);
            let q: Pt = mem.take::<Pt>(p, n);
            let head: i64 = mem.copy::<i64>(p, 0);
            let s = mem.slice::<i64>(p, n, 2);
            let r = q.x * 100000 + q.y * 10000 + q.tag * 1000 + head + s[0] + s[1];
            mem.free(p, n * 3);
            ret r;
        }",
    );
    assert_eq!(v, 345106);
}

#[test]
fn atomics_behave_like_plain_memory_single_threaded() {
    let (v, _) = matches_interp(
        "fn main() -> i64 {
            let p = mem.alloc(8);
            atomic.store(p, 0, 5);
            let a: i64 = atomic.fetch_add(p, 0, 3);
            let b: i64 = atomic.cas(p, 0, 8, 20);
            let c: i64 = atomic.cas(p, 0, 8, 30);
            let d: i64 = atomic.load(p, 0);
            mem.free(p, 8);
            ret a * 1000000 + b * 10000 + c * 100 + d;
        }",
    );
    assert_eq!(v, 5082020);
}

#[test]
fn sync_wait_returns_on_mismatch_and_wake_is_a_noop() {
    let (v, _) = matches_interp(
        "fn main() -> i64 eff { mem, raw_mem, sync, diverge } {
            let p = mem.alloc(16);
            atomic.store(p, 0, 6);
            atomic.store(p, 8, 4294967301);
            sync.wait(p, 8, 6);
            sync.wake_one(p, 8);
            let v = atomic.load(p, 8);
            mem.free(p, 16);
            ret v;
        }",
    );
    assert_eq!(v, 4294967301);
}

#[test]
fn sync_traps_on_equal_low_words_or_unaligned_addresses() {
    for call in [
        "sync.wait(p, 8, 8589934597)",
        "sync.wait(p, 4, 7)",
        "sync.wake_one(p, 4)",
    ] {
        traps(&format!(
            "fn main() -> i64 eff {{ mem, raw_mem, sync, diverge }} {{
                let p = mem.alloc(16);
                atomic.store(p, 8, 4294967301);
                {call};
                ret 0;
            }}"
        ));
    }
}

#[test]
fn runtime_is_emitted_only_when_used() {
    let plain = "fn main() -> i64 { let s = slice.from_str(\"a\"); ret s[0]; }";
    let emit = |src| {
        let (wasm, plan) = capture(true, || {
            CodegenWasm::compile_to_wasm_bytes(&parse(src)).unwrap()
        });
        (wasm, plan.unwrap())
    };
    let (wasm, plan) = emit(plain);
    assert!(plan.planned.is_empty());
    assert!(plan.spans.iter().all(|s| s.section != "global"));
    let section = |wasm: &[u8]| {
        node(
            wasm,
            "const m = new WebAssembly.Module(fs.readFileSync(process.argv[1])); \
             console.log(WebAssembly.Module.imports(m).length + ' ' + Object.keys(e).sort().join());",
        )
    };
    assert_eq!(section(&wasm), "0 main,memory");

    let alloc = "fn main() -> i64 { let p = mem.alloc(8); mem.free(p, 8); ret 0; }";
    let (with, plan) = emit(alloc);
    assert_eq!(section(&with), "0 main,memory");
    assert_eq!(
        plan.planned,
        BTreeSet::from(["$rt_MemAlloc".into(), "$rt_MemFree".into()])
    );
}

#[test]
fn unsupported_intrinsics_fail_closed() {
    for src in [
        "fn w(own x: i64) -> i64 { ret x; } fn main() -> i64 { let t = thread.spawn(w, 1); ret thread.join(t); }",
        "fn main() -> i64 { os.exit(1); ret 0; }",
        "fn main() -> i64 { ret os.env_len(\"HOME\"); }",
        "fn main() -> i64 { let e = os.env(\"HOME\"); ret e.len; }",
        "fn main() -> i64 { ret os.syscall6(1, 0, 0, 0, 0, 0, 0); }",
        "fn main() -> i64 { ret clock.now_ns(); }",
        "fn main() -> i64 eff { fs } { match fs.open(\"/x\", 0, 0) { FileResult::Ok(f) => { let _ = fs.close(f); }, FileResult::Err(_) => {} } ret 0; }",
    ] {
        let err = CodegenWasm::compile_to_wasm_bytes(&parse(src)).expect_err(src);
        assert!(err.contains("E_TARGET_UNSUPPORTED"), "{}: {}", src, err);
    }
}

#[test]
fn literal_memory_does_not_allocate_a_stack_global() {
    let module = ir("fn main() -> i64 { let s = slice.from_str(\"a\"); ret s[0]; }");
    let wasm = CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap();
    let mut offset = 8;
    while offset < wasm.len() {
        assert_ne!(wasm[offset], 6);
        offset += 1;
        let mut len = 0;
        for shift in (0..35).step_by(7) {
            let byte = wasm[offset];
            offset += 1;
            len |= usize::from(byte & 127) << shift;
            if byte < 128 {
                break;
            }
        }
        offset += len;
    }
    assert_eq!(offset, wasm.len());
}

#[test]
fn unreferenced_module_entries_leave_the_binary_unchanged() {
    let mut module = ir("fn main() -> i64 { ret 42; }");
    let expected = CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap();
    module.strings.push("unreferenced".into());
    module.externs.push(IrExtern {
        name: "unused".into(),
        arg_tys: vec![IrType::Ptr],
        ret_ty: IrType::I32,
    });
    module
        .used_intrinsics
        .extend([IntrinsicKind::IoWriteFloat, IntrinsicKind::MemAlloc]);
    let (bytes, plan) = capture(true, || {
        CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap()
    });
    assert_eq!(bytes, expected);
    let plan = plan.unwrap();
    assert!(plan.imports.is_empty());
    assert_eq!(plan.exports, BTreeSet::from(["main".into()]));
    assert_eq!(plan.spans.len(), 1);
}

#[test]
fn free_without_alloc_checks_the_heap_bound() {
    let module = ir("pub fn dispose(p: i64) eff { mem } { mem.free(p, 8); }");
    let (wasm, plan) = capture(true, || {
        CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap()
    });
    let plan = plan.unwrap();
    assert_eq!(plan.planned, BTreeSet::from(["$rt_MemFree".into()]));
    let globals: Vec<_> = plan
        .spans
        .iter()
        .filter(|s| s.section == "global")
        .collect();
    let top = globals.iter().position(|s| s.owner == "$heap_top").unwrap();
    let free = plan
        .spans
        .iter()
        .find(|s| s.owner == "$rt_MemFree")
        .unwrap();
    let get = free
        .relocations
        .iter()
        .find(|e| e.target == "$heap_top")
        .unwrap();
    assert_eq!(&wasm[get.offset..get.offset + 2], &[0x23, top as u8]);
}

#[test]
fn pal_page_separates_static_stack_and_growing_heap() {
    let src = r#"
        struct Pair { x: i64, y: i64 }
        pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 {
            let s = slice.from_str("hello");
            let v = Pair { x: page[0], y: page[8191] };
            let p = mem.alloc(1000000);
            mem.store_u8(p, 0, 200);
            mem.store_u8(p, 999999, 11);
            page[1] = p;
            page[2] = s[0] + s[4] + mem.load_u8(p, 0) + mem.load_u8(p, 999999);
            mem.free(p, 1000000);
            ret v.x + v.y;
        }
    "#;
    let wasm = CodegenWasm::compile_to_wasm_bytes(&parse(src)).unwrap();
    let result = node(
        &wasm,
        r#"
        const assert = require("node:assert/strict");
        assert.deepEqual(WebAssembly.Module.imports(r.module), []);
        const g = e.word_pal_page_base;
        assert(g instanceof WebAssembly.Global);
        const base = g.value;
        assert.equal(base, 65536 + 8);
        assert.throws(() => { g.value = 0; }, TypeError);
        const before = e.memory.buffer;
        assert.equal(before.byteLength, 3 * 65536);
        const page = () => new DataView(e.memory.buffer, base, 65536);
        assert(new Uint8Array(before, base, 65536).every(v => v === 0));
        page().setBigInt64(0, 7n, true);
        page().setBigInt64(65528, 9007199254740993n, true);
        for (let i = 0; i < 2; ++i) {
            assert.equal(e.word_pal_v1_step(base), 9007199254741000n);
            assert(page().getBigInt64(8, true) >= BigInt(base + 65536));
            assert.equal(page().getBigInt64(16, true), 426n);
            assert.equal(page().getBigInt64(65528, true), 9007199254740993n);
            assert.equal(Buffer.from(e.memory.buffer, 65536, 5).toString(), "hello");
            assert.equal(before.byteLength, 0);
            e.memory.grow(1);
        }
        console.log("ok");
    "#,
    );
    assert_eq!(result, "ok");
}

#[test]
fn pal_static_data_without_heap_still_reserves_the_entire_page() {
    let src = r#"
        pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 {
            let s = slice.from_str("pal");
            page[8191] = s[0];
            ret 0;
        }
    "#;
    let wasm = CodegenWasm::compile_ir_to_wasm_bytes(&ir(src)).unwrap();
    let result = node(
        &wasm,
        r#"
        const base = e.word_pal_page_base.value;
        const status = e.word_pal_v1_step(base);
        const last = new DataView(e.memory.buffer).getBigInt64(base + 65528, true);
        console.log(base, e.memory.buffer.byteLength, String(status), String(last));
    "#,
    );
    assert_eq!(result, "65544 196608 0 112");
}

#[test]
fn pal_modules_reject_implicit_writer_and_explicit_function_imports() {
    for source in [
        r#"pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 eff { io } { io.print(1.5); ret 0; }"#,
        r#"extern "C" fn host() -> i64;
           pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 eff { ffi } { ret host(); }"#,
    ] {
        let error = CodegenWasm::compile_ir_to_wasm_bytes(&ir(source)).unwrap_err();
        assert!(error.contains("E_PAL_BOUNDARY"), "{error}");
    }
}

#[test]
fn pal_requires_the_exclusive_i64_array_export() {
    for signature in [
        "inout page: [i64; 8191]",
        "view page: [i64; 8192]",
        "inout page: [u8; 65536]",
        "inout page: [i64; 8192], x: i64",
        "inout page: i64",
    ] {
        let src = format!("pub extern \"C\" fn word_pal_v1_step({signature}) -> i64 {{ ret 0; }}");
        assert!(
            CodegenWasm::compile_to_wasm_bytes(&parse(&src))
                .unwrap_err()
                .contains("word_pal_v1_step"),
            "{signature}"
        );
    }
    let src = r#"pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i32 { ret 0; }"#;
    assert!(CodegenWasm::compile_ir_to_wasm_bytes(&ir(src))
        .unwrap_err()
        .contains("word_pal_v1_step"));
    let other = r#"pub extern "C" fn other(inout page: [i64; 8192]) -> i64 { ret 0; }"#;
    let wasm = CodegenWasm::compile_to_wasm_bytes(&parse(other)).unwrap();
    assert_eq!(
        node(&wasm, "console.log(Object.keys(e).sort().join());"),
        "memory,other"
    );
}
