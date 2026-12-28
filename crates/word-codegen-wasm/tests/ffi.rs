use std::cell::RefCell;
use std::fs;
use std::process::Command;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use word_ast::ast::Program;
use word_codegen_wasm::CodegenWasm;
use word_ir_interp::{interpret_entry_with_hosts, HostRegistry, InterpVal};
use word_ir_lower::{compile_to_ir, LowerOptions};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn parse(src: &str) -> Program {
    let tokens = word_parse::lexer::tokenize(src).expect("tokenize");
    word_parse::parser::Parser::new(tokens)
        .parse_program()
        .expect("parse")
}

fn compile_to_wasm_bytes(program: &Program) -> Result<Vec<u8>, String> {
    word_codegen_wasm::validate_pal_source(program)?;
    let module = compile_to_ir(
        program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )?;
    CodegenWasm::compile_ir_to_wasm_bytes(&module)
}

fn compile(src: &str) -> Vec<u8> {
    compile_to_wasm_bytes(&parse(src)).expect("compile wasm")
}

fn node(wasm: &[u8], env: &str, body: &str) -> Option<String> {
    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("SKIP wasm execution: node is not installed");
        return None;
    }
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path =
        std::env::temp_dir().join(format!("word_wasm_ffi_{}_{}.wasm", std::process::id(), id));
    fs::write(&path, wasm).expect("write wasm");
    let script = format!(
        "const fs=require('fs');const log=[];let e;\
         const dv=()=>new DataView(e.memory.buffer);\
         const env={{{}}};\
         WebAssembly.instantiate(fs.readFileSync(process.argv[1]),{{env}}).then(r=>{{e=r.instance.exports;{}}});",
        env, body
    );
    let output = Command::new("node")
        .args(["-e", &script])
        .arg(&path)
        .output()
        .expect("run node");
    let _ = fs::remove_file(&path);
    assert!(
        output.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Some(String::from_utf8_lossy(&output.stdout).trim().to_string())
}

fn interp(src: &str, hosts: &HostRegistry) -> i64 {
    let ir = compile_to_ir(
        &parse(src),
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .expect("compile_to_ir");
    match interpret_entry_with_hosts(&ir, hosts)
        .expect("interpret")
        .ret
    {
        InterpVal::Scalar(v) => v,
        other => panic!("unexpected {:?}", other),
    }
}

fn check_main(src: &str, env: &str, hosts: &HostRegistry) -> i64 {
    let expected = interp(src, hosts);
    if let Some(actual) = node(&compile(src), env, "console.log(String(e.main()));") {
        assert_eq!(actual, expected.to_string(), "wasm vs interpreter");
    }
    expected
}

#[test]
fn imported_functions_follow_the_c_abi_and_canonicalise_returns() {
    let src = r#"
        extern "C" {
            fn h_u8(x: i64) -> u8 eff { ffi };
            fn h_i8(x: i64) -> i8 eff { ffi };
            fn h_u16(x: i64) -> u16 eff { ffi };
            fn h_i16(x: i64) -> i16 eff { ffi };
            fn h_u32(x: i64) -> u32 eff { ffi };
            fn h_i32(x: i64) -> i32 eff { ffi };
            fn h_usize(x: i64) -> usize eff { ffi };
            fn h_bool(x: i64) -> bool eff { ffi };
            fn h_u64(x: u64) -> u64 eff { ffi };
            fn h_f32(x: f32, y: f32) -> f32 eff { ffi };
            fn h_f64(x: f64, y: i32, z: i64) -> f64 eff { ffi };
            fn h_many(a: i64, b: i32, c: u8, d: f64, e: f32, f: i16, g: u32, h: i64, i: i8, j: u16) -> i64 eff { ffi };
        }
        fn main() -> i64 eff { ffi } {
            let a: i64 = h_u8(1) as i64;
            let b: i64 = h_i8(1) as i64;
            let c: i64 = h_u16(1) as i64;
            let d: i64 = h_i16(1) as i64;
            let e: i64 = h_u32(1) as i64;
            let f: i64 = h_i32(1) as i64;
            let g: usize = h_usize(1);
            let h: i64 = 0;
            if h_bool(1) { h = 1000000; }
            let big: u64 = h_u64(5 as u64);
            let fl: f32 = h_f32(1.5, 2.25);
            let dl: f64 = h_f64(0.5, -3, 40);
            let m: i64 = h_many(1, -2, 250, 3.5, 4.5, -300, 4000000000, 7, -8, 60000);
            let q: i64 = (fl as i64) + (dl as i64) * 100 + ((big >> 40) as i64);
            ret a + b * 3 + c * 5 + d * 7 + e + f * 11 + (g as i64) + h + q + m;
        }
    "#;
    let mut hosts = HostRegistry::new();
    hosts.register("h_u8", |_, _| Ok(511));
    hosts.register("h_i8", |_, _| Ok(255));
    hosts.register("h_u16", |_, _| Ok(-1));
    hosts.register("h_i16", |_, _| Ok(65535));
    hosts.register("h_u32", |_, _| Ok(-1));
    hosts.register("h_i32", |_, _| Ok(-5));
    hosts.register("h_usize", |_, _| Ok(4294967295));
    hosts.register("h_bool", |_, _| Ok(1));
    hosts.register("h_u64", |_, a| Ok((u64::MAX - a[0] as u64) as i64));
    hosts.register("h_f32", |_, a| {
        let v = f32::from_bits(a[0] as u32) * f32::from_bits(a[1] as u32) * 8.0;
        Ok(i64::from(v.to_bits()))
    });
    hosts.register("h_f64", |_, a| {
        let v = f64::from_bits(a[0] as u64) + a[1] as f64 + a[2] as f64;
        Ok(v.to_bits() as i64)
    });
    hosts.register("h_many", |_, a| {
        let d = f64::from_bits(a[3] as u64);
        let e = f64::from(f32::from_bits(a[4] as u32));
        Ok(a[0]
            + 2 * a[1]
            + 3 * a[2]
            + (10.0 * d) as i64
            + (100.0 * e) as i64
            + a[5]
            + a[6]
            + 5 * a[7]
            + 7 * a[8]
            + a[9])
    });
    let env = "h_u8:()=>511,h_i8:()=>255,h_u16:()=>-1,h_i16:()=>65535,h_u32:()=>-1,h_i32:()=>-5,\
        h_usize:()=>-1,h_bool:()=>1,h_u64:x=>BigInt.asIntN(64,18446744073709551615n-BigInt.asUintN(64,x)),\
        h_f32:(x,y)=>x*y*8,h_f64:(x,y,z)=>x+y+Number(z),\
        h_many:(a,b,c,d,f,g,h,i,j,k)=>a+BigInt(2*b+3*c+10*d+100*f+g+(h>>>0))+5n*i+BigInt(7*j+k)";
    check_main(src, env, &hosts);
}

#[test]
fn unit_externs_slices_strings_and_inout_pointers() {
    let src = r#"
        struct Box3 { a: i64, b: i64, c: f64 }
        extern "C" fn sum(view s: Slice<u8>) -> i64 eff { ffi };
        extern "C" fn bump(inout b: Box3) eff { ffi };
        extern "C" fn read(view b: Box3) -> i64 eff { ffi };
        extern "C" fn twice(inout x: i64) eff { ffi };
        extern "C" fn note(x: i64) eff { ffi };
        fn main() -> i64 eff { ffi } {
            let s: i64 = sum(slice.from_str("WORD"));
            let b = Box3 { a: 5, b: 6, c: 1.5 };
            bump(b);
            let n: i64 = 21;
            twice(n);
            note(s);
            note(n);
            ret read(b) * 100000 + s * 100 + n + (b.c as i64);
        }
    "#;
    let mut hosts = HostRegistry::new();
    let seen = Rc::new(RefCell::new(Vec::new()));
    let sink = seen.clone();
    hosts.register("note", move |_, a| {
        sink.borrow_mut().push(a[0].to_string());
        Ok(0)
    });
    hosts.register("sum", |ctx, a| {
        Ok(ctx
            .read(a[0], a[1] as usize)?
            .iter()
            .map(|&b| i64::from(b))
            .sum())
    });
    let word = |ctx: &word_ir_interp::HostCtx<'_>, at: i64| -> Result<i64, String> {
        let bytes = ctx.read(at, 8)?;
        Ok(i64::from_le_bytes(bytes.try_into().map_err(|_| "short")?))
    };
    hosts.register("bump", move |ctx, a| {
        let x = word(ctx, a[0])?;
        ctx.write(a[0], &(x + 37).to_le_bytes())?;
        ctx.write(a[0] + 16, &9.5f64.to_le_bytes())?;
        Ok(0)
    });
    hosts.register("read", move |ctx, a| {
        Ok(word(ctx, a[0])? + word(ctx, a[0] + 8)?)
    });
    hosts.register("twice", move |ctx, a| {
        let x = word(ctx, a[0])?;
        ctx.write(a[0], &(x * 2).to_le_bytes())?;
        Ok(0)
    });
    let env = "sum:(p,n)=>{let t=0;for(const b of new Uint8Array(e.memory.buffer,p,n))t+=b;return BigInt(t);},\
        bump:p=>{dv().setBigInt64(p,dv().getBigInt64(p,true)+37n,true);dv().setFloat64(p+16,9.5,true);},\
        read:p=>dv().getBigInt64(p,true)+dv().getBigInt64(p+8,true),\
        twice:p=>{dv().setBigInt64(p,dv().getBigInt64(p,true)*2n,true);},\
        note:x=>{log.push(String(x));}";
    let expected = check_main(src, env, &hosts);
    let notes = seen.borrow().join(",");
    if let Some(out) = node(
        &compile(src),
        env,
        "const v=e.main();console.log(v+'|'+log.join(','));",
    ) {
        assert_eq!(out, format!("{}|{}", expected, notes));
    }
}

#[test]
fn exported_functions_use_c_types_under_their_raw_names() {
    let src = r#"
        struct Acc { total: i64, hits: i64 }
        pub extern "C" fn mix(a: i8, b: u8, c: i16, d: u16, e: i32, f: u32) -> i64 {
            ret (a as i64) + (b as i64) * 1000 + (c as i64) * 1000000 + (d as i64) * 100000000000
                + (e as i64) + (f as i64);
        }
        pub extern "C" fn narrow_ret(x: i8) -> i8 { ret x; }
        pub extern "C" fn flag(b: bool) -> bool { ret !b; }
        pub extern "C" fn wide(x: u64) -> u64 { ret x >> 1; }
        pub extern "C" fn single(x: f32, y: f32) -> f32 { ret x * y; }
        pub extern "C" fn double(x: f64, y: f64) -> f64 { ret x / y; }
        pub extern "C" fn size(x: usize) -> usize { ret x; }
        pub extern "C" fn huge() -> usize { let x: u64 = 4294967296; ret x as usize; }
        pub extern "C" fn total(view s: Slice<u8>) -> i64 {
            let i: i64 = 0;
            let t: i64 = 0;
            while i < s.len { t = t + s[i]; i = i + 1; }
            ret t;
        }
        pub extern "C" fn add_into(inout acc: Acc, inout last: i64) { acc.total = acc.total + last; acc.hits = acc.hits + 1; }
        pub extern "C" fn set(inout x: i64) { x = x + 1; }
        pub extern "C" fn toggle(inout b: bool) { b = !b; }
    "#;
    let body = "const u=new Uint8Array(e.memory.buffer);u.set([1,2,3,250],64);\
        dv().setBigInt64(128,10n,true);dv().setBigInt64(136,0n,true);dv().setBigInt64(160,32n,true);\
        e.add_into(128,160);dv().setBigInt64(200,41n,true);e.set(200);u[300]=1;e.toggle(300);\
        let trapped=false;try{e.huge();}catch(_){trapped=true;}\
        console.log([e.mix(-1,255,-2,65535,-7,-1),e.mix(511,511,0,0,0,0),e.narrow_ret(255),e.flag(0),e.flag(1),\
        BigInt.asUintN(64,e.wide(-1n)),e.single(1.5,0.1),e.double(1,0),e.size(-1)>>>0,e.total(64,4),\
        dv().getBigInt64(128,true),dv().getBigInt64(136,true),dv().getBigInt64(200,true),u[300],trapped].join(' '));";
    if let Some(out) = node(&compile(src), "", body) {
        let mix = -1 + 255 * 1000 - 2 * 1_000_000 + 65535 * 100_000_000_000i64 - 7 + 4294967295;
        let single = f64::from(1.5f32 * 0.1f32);
        assert_eq!(
            out,
            format!(
                "{} {} -1 1 0 9223372036854775807 {} Infinity 4294967295 256 42 1 42 0 true",
                mix,
                -1 + 255 * 1000,
                single
            )
        );
    }
}

#[test]
fn drop_order_generics_and_droppable_enum_payload_trace_through_imports() {
    let src = r#"
        extern "C" fn trace(x: i64) eff { ffi };
        struct Guard { id: i64 }
        drop Guard(g) eff { ffi } { trace(g.id); }
        struct Two { a: Guard, b: Guard }
        enum Slot { Full(Guard), Empty }
        struct Pair<A, B> { a: A, b: B }
        fn pick<T>(x: T, y: T, first: bool) -> T { if first { ret x; } ret y; }
        fn scalar(x: f64) -> f32 { ret x as f32; }
        fn eat(own g: Guard) -> i64 { ret g.id; }
        fn run(n: i64) -> i64 eff { ffi } {
            let a = Guard { id: 1 };
            let b = Guard { id: 2 };
            a = Guard { id: 3 };
            let t = Two { a: Guard { id: 4 }, b: Guard { id: 5 } };
            let s = Slot::Full(Guard { id: 6 });
            let got: i64 = match s {
                Slot::Full(g) => g.id,
                Slot::Empty => 0,
            };
            trace(100);
            let c: i64 = eat(Guard { id: 7 });
            if n > 0 {
                let inner = Guard { id: 8 };
                let moved = eat(b);
                trace(moved);
            }
            ret got + c;
        }
        fn main() -> i64 eff { ffi } {
            let p: Pair<i64, f64> = Pair<i64, f64> { a: 4, b: 2.5 };
            let x: i64 = pick::<i64>(p.a, 9, true);
            let y: f64 = pick::<f64>(p.b, 0.5, false);
            let z: f32 = scalar(y * 3.0);
            trace(run(1));
            trace(run(0));
            ret x * 1000 + (z as i64);
        }
    "#;
    let seen = Rc::new(RefCell::new(Vec::new()));
    let sink = seen.clone();
    let mut hosts = HostRegistry::new();
    hosts.register("trace", move |_, a| {
        sink.borrow_mut().push(a[0].to_string());
        Ok(0)
    });
    let expected = interp(src, &hosts);
    let trace = seen.borrow().join(",");
    assert!(!trace.is_empty());
    if let Some(out) = node(
        &compile(src),
        "trace:x=>{log.push(String(x));}",
        "const v=e.main();console.log(v+'|'+log.join(','));",
    ) {
        assert_eq!(out, format!("{}|{}", expected, trace));
    }
}

#[test]
fn imports_shift_function_indices_and_export_section_is_well_formed() {
    let src = r#"
        extern "C" fn labs(x: i64) -> i64 eff { ffi };
        extern "C" fn sqrt(x: f64) -> f64 eff { ffi };
        fn helper(n: i64) -> i64 eff { ffi } { if n <= 0 { ret 0; } ret labs(0 - n) + helper(n - 1); }
        pub fn api(n: i64) -> i64 eff { ffi } { ret helper(n); }
        pub extern "C" fn root(x: f64) -> f64 eff { ffi } { ret sqrt(x); }
        fn main() -> i64 eff { ffi } { ret helper(10) + (root(81.0) as i64); }
    "#;
    check_main(
        src,
        "labs:x=>x<0n?-x:x,sqrt:Math.sqrt",
        &HostRegistry::new(),
    );
    let wasm = compile(src);
    if let Some(out) = node(
        &wasm,
        "labs:x=>x<0n?-x:x,sqrt:Math.sqrt",
        "const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));\
         console.log(JSON.stringify([WebAssembly.Module.imports(m).map(i=>i.module+'.'+i.name),\
         Object.keys(e).sort(),String(e.api(4n)),e.root(16)]));",
    ) {
        assert_eq!(
            out,
            r#"[["env.labs","env.sqrt"],["api","main","memory","root"],"10",4]"#
        );
    }
}

#[test]
fn scalar_imports_can_access_memory_even_without_stack_slots() {
    let wasm = compile(
        r#"
        extern "C" fn seed() -> i64 eff { ffi };
        fn main() -> i64 eff { ffi } { ret seed(); }
        "#,
    );
    if let Some(out) = node(
        &wasm,
        "seed:()=>dv().getBigInt64(0,true)",
        "dv().setBigInt64(0,42n,true);console.log(e.main().toString());",
    ) {
        assert_eq!(out, "42");
    }
}

#[test]
fn conflicting_export_names_are_rejected() {
    let program = parse("pub extern \"C\" fn memory(inout x: i64) { x = 1; }");
    let error = compile_to_wasm_bytes(&program).expect_err("duplicate export");
    assert!(
        error.contains("duplicate export name 'memory'"),
        "{}",
        error
    );
}

#[test]
fn usize_argument_beyond_wasm32_size_t_traps_instead_of_truncating() {
    let src = r#"
        extern "C" fn take(n: usize) eff { ffi };
        pub fn pass(n: usize) -> i64 eff { ffi } { take(n); ret 1; }
        fn main() -> i64 { ret 0; }
    "#;
    if let Some(out) = node(
        &compile(src),
        "take:n=>{log.push(String(n>>>0));}",
        "e.pass(4294967295n);let t=false;try{e.pass(4294967296n);}catch(_){t=true;}console.log(log.join(',')+' '+t);",
    ) {
        assert_eq!(out, "4294967295 true");
    }
}
