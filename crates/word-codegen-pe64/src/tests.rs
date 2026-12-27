use super::*;
use std::collections::BTreeSet;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use word_ir::{BasicBlock, BlockId, ConstEnv, IrType, TypeLayouts};
use word_ir::{IrBinOp, IrExtern, IrUnOp};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

static PE_TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

fn image_path() -> std::path::PathBuf {
    let id = PE_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("word_pe64_{}_{id}.exe", std::process::id()))
}

fn write_image(prog: &Program, expected: &[u8]) -> std::path::PathBuf {
    let path = image_path();
    compile_to_pe64(prog, path.to_str().unwrap()).expect("compile_to_pe64 failed");
    assert_eq!(fs::read(&path).unwrap(), expected);
    #[cfg(unix)]
    {
        let out = Command::new("file").arg(&path).output().expect("file");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{text}");
        for needle in ["PE32+ executable", "(console)", "x86-64", "MS Windows"] {
            assert!(text.contains(needle), "{text}");
        }
    }
    path
}

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("lex failed");
    let mut parser = Parser::new(tokens);
    parser.parse_program().expect("parse failed")
}

fn read_u16(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

fn read_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

fn read_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

fn read_cstr(buf: &[u8], off: usize) -> String {
    let end = buf[off..]
        .iter()
        .position(|&b| b == 0)
        .map(|p| off + p)
        .unwrap_or(buf.len());
    String::from_utf8_lossy(&buf[off..end]).into_owned()
}

fn rva_to_file_offset(pe: &[u8], rva: u32) -> Option<usize> {
    let pe_off = read_u32(pe, 0x3C) as usize;
    let num_sections = read_u16(pe, pe_off + 6) as usize;
    let opt_size = read_u16(pe, pe_off + 20) as usize;
    let sec_table = pe_off + 24 + opt_size;
    for i in 0..num_sections {
        let sh = sec_table + i * 40;
        let vsize = read_u32(pe, sh + 8);
        let vaddr = read_u32(pe, sh + 12);
        let raw_size = read_u32(pe, sh + 16);
        let raw_ptr = read_u32(pe, sh + 20);
        let span = vsize.max(raw_size);
        if rva >= vaddr && rva < vaddr + span {
            return Some((raw_ptr + (rva - vaddr)) as usize);
        }
    }
    None
}

fn parse_pe_imports(pe: &[u8]) -> Vec<(String, Vec<String>)> {
    let pe_off = read_u32(pe, 0x3C) as usize;
    let opt_off = pe_off + 24;
    let imp_rva = read_u32(pe, opt_off + 120);
    let imp_size = read_u32(pe, opt_off + 124);
    if imp_rva == 0 || imp_size == 0 {
        return Vec::new();
    }
    let mut desc_off = rva_to_file_offset(pe, imp_rva).expect("valid import dir RVA");
    let mut result = Vec::new();
    loop {
        let orig_first_thunk = read_u32(pe, desc_off);
        let name_rva = read_u32(pe, desc_off + 12);
        let first_thunk = read_u32(pe, desc_off + 16);
        if orig_first_thunk == 0 && name_rva == 0 && first_thunk == 0 {
            break;
        }
        let dll_name = read_cstr(
            pe,
            rva_to_file_offset(pe, name_rva).expect("valid DLL name RVA"),
        );
        let mut thunk_off = rva_to_file_offset(pe, orig_first_thunk).expect("valid ILT RVA");
        let mut iat_off = rva_to_file_offset(pe, first_thunk).expect("valid IAT RVA");
        let mut funcs = Vec::new();
        loop {
            let ilt_entry = read_u64(pe, thunk_off);
            let iat_entry = read_u64(pe, iat_off);
            assert_eq!(ilt_entry, iat_entry, "ILT and initial IAT must match");
            if ilt_entry == 0 {
                break;
            }
            let hn_off = rva_to_file_offset(pe, ilt_entry as u32).expect("valid Hint/Name RVA");
            let fn_name = read_cstr(pe, hn_off + 2);
            funcs.push(fn_name);
            thunk_off += 8;
            iat_off += 8;
        }
        result.push((dll_name, funcs));
        desc_off += 20;
    }
    result
}

fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u64) * 8;
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

#[test]
fn test_minimal_ret42_pe32_plus_size_headers_wx_aslr_file_and_determinism() {
    let prog = parse("fn main() -> i64 { ret 42; }");
    let pe1 = compile_to_pe64_bytes(&prog).expect("compile_to_pe64_bytes failed");
    let pe2 = compile_to_pe64_bytes(&prog).expect("second compile failed");

    assert!(
        pe1.len() <= 1536,
        "minimal ret 42 .exe must be <= 1,536 bytes, got {}",
        pe1.len()
    );
    assert_eq!(pe1.len(), 1536);

    assert_eq!(sha256(&pe1), sha256(&pe2));

    assert_eq!(&pe1[0..2], b"MZ");
    let e_lfanew = read_u32(&pe1, 0x3C);
    assert_eq!(e_lfanew, 0x40);
    assert_eq!(&pe1[0x40..0x44], b"PE\0\0");

    assert_eq!(read_u16(&pe1, 0x44), 0x8664);
    assert_eq!(read_u16(&pe1, 0x46), 2);
    assert_eq!(read_u32(&pe1, 0x48), 0);
    assert_eq!(read_u16(&pe1, 0x54), 0x00F0);
    assert_eq!(read_u16(&pe1, 0x56), 0x0022);

    let opt = 0x58;
    assert_eq!(read_u16(&pe1, opt), 0x020B);
    assert_eq!(read_u32(&pe1, opt + 16), 0x1000);
    assert_eq!(read_u32(&pe1, opt + 20), 0x1000);
    assert_eq!(read_u32(&pe1, opt + 32), 0x1000);
    assert_eq!(read_u32(&pe1, opt + 36), 0x0200);
    assert_eq!(read_u16(&pe1, opt + 40), 6);
    assert_eq!(read_u16(&pe1, opt + 48), 6);
    assert_eq!(read_u16(&pe1, opt + 68), 3);
    assert_eq!(read_u16(&pe1, opt + 70), 0x8160);
    assert_eq!(read_u32(&pe1, opt + 108), 16);

    let imp_rva = read_u32(&pe1, opt + 112 + 8);
    let imp_sz = read_u32(&pe1, opt + 112 + 12);
    assert_ne!(imp_rva, 0);
    assert_eq!(imp_sz, 40);
    let iat_rva = read_u32(&pe1, opt + 112 + 12 * 8);
    let iat_sz = read_u32(&pe1, opt + 112 + 12 * 8 + 4);
    assert_eq!(iat_rva, 0x2000);
    assert_eq!(iat_sz, 16);

    let sec0 = opt + 240;
    assert_eq!(&pe1[sec0..sec0 + 8], b".text\0\0\0");
    let text_chars = read_u32(&pe1, sec0 + 36);
    assert_eq!(text_chars, 0x6000_0020);
    assert_eq!(
        text_chars & 0x8000_0000,
        0,
        ".text MUST NOT be writable (W^X)"
    );

    let sec1 = sec0 + 40;
    assert_eq!(&pe1[sec1..sec1 + 8], b".rdata\0\0");
    let rdata_chars = read_u32(&pe1, sec1 + 36);
    assert_eq!(rdata_chars, 0x4000_0040);
    assert_eq!(
        rdata_chars & 0x2000_0000,
        0,
        ".rdata MUST NOT be executable"
    );

    let imports = parse_pe_imports(&pe1);
    assert_eq!(
        imports,
        vec![("KERNEL32.dll".to_string(), vec!["ExitProcess".to_string()])]
    );

    let path = write_image(&prog, &pe1);
    #[cfg(windows)]
    assert_eq!(Command::new(&path).status().unwrap().code(), Some(42));
    fs::remove_file(path).unwrap();
}

#[test]
fn sync_imports_are_conditional_and_wait_uses_space_above_shadow_store() {
    for (body, names) in [
        ("sync.wait(8, 0, 1);", vec!["RtlWaitOnAddress"]),
        ("sync.wake_one(8, 0);", vec!["RtlWakeAddressSingle"]),
        (
            "sync.wake_one(8, 0); sync.wait(8, 0, 1); sync.wake_one(8, 0);",
            vec!["RtlWaitOnAddress", "RtlWakeAddressSingle"],
        ),
    ] {
        let program = parse(&format!("fn main() -> i64 {{ {body} ret 0; }}"));
        let module = compile_to_ir(
            &program,
            LowerOptions {
                keep_pub_exports: false,
            },
        )
        .unwrap();
        let pe = compile_ir_to_pe64_bytes(&module).unwrap();
        assert_eq!(compile_to_pe64_bytes(&program).unwrap(), pe);
        assert_eq!(
            parse_pe_imports(&pe),
            vec![
                ("KERNEL32.dll".into(), vec!["ExitProcess".into()]),
                (
                    "ntdll.dll".into(),
                    names.iter().map(|s| s.to_string()).collect()
                ),
            ]
        );
        let layout = FnLayout::build(&module.functions[0]).unwrap();
        assert_eq!((layout.frame.size + 8) % 16, 0);
        if names.contains(&"RtlWaitOnAddress") {
            assert!(layout.spill_base >= 40);
            let setup = [
                0x40, 0x89, 0x44, 0x24, 32, 0x48, 0x8d, 0x54, 0x24, 32, 0x41, 0xb8, 4, 0, 0, 0,
                0x45, 0x31, 0xc9, 0xff, 0x15,
            ];
            assert!(pe.windows(setup.len()).any(|w| w == setup));
        } else {
            assert_eq!(layout.spill_base, 32);
        }
    }
}

#[test]
fn test_dce_omits_unused_imports_from_dead_functions() {
    let src = r#"
            fn dead_io_and_mem() -> i64 {
                io.write_str("never emitted");
                let p: i64 = mem.alloc(4096);
                let t: i64 = clock.now_ns();
                mem.free(p, 4096);
                ret t;
            }
            fn main() -> i64 {
                ret 7;
            }
        "#;
    let prog = parse(src);
    let pe = compile_to_pe64_bytes(&prog).expect("compile failed");
    let imports = parse_pe_imports(&pe);
    assert_eq!(
        imports,
        vec![("KERNEL32.dll".to_string(), vec!["ExitProcess".to_string()])],
        "dead functions must not drag in WriteFile/VirtualAlloc/QPC imports"
    );
    assert_eq!(pe.len(), 1536);
}

#[test]
fn test_complex_program_and_conditional_imports() {
    let src = r#"
            const BASE: i64 = 10;
            const LIMIT: i64 = BASE * 2 + 5;
            const GREETING: Slice<u8> = "WORD PE32+ OK\n";

            enum Status {
                Ok = 200,
                Created = 201,
                Error = 500
            }

            struct Inner {
                val: i64 = 7,
                tag: u8 = 3
            }

            struct Outer {
                inner: Inner,
                code: Status = Status::Ok
            }

            fn sum_slice(s: Slice<u8>, extra: i64) -> i64 {
                let acc: i64 = extra;
                let i: i64 = 0;
                while i < s.len {
                    let b: u8 = slice.load_u8(s, i);
                    acc = acc + b;
                    i = i + 1;
                    if i == 100 {
                        break;
                    }
                }
                ret acc;
            }

            fn many_args(a: i64, b: i64, c: i64, s: Slice<u8>, d: i64) -> i64 {
                ret a + b + c + s.len + d;
            }

            fn fact(n: i64) -> i64 {
                if n <= 1 {
                    ret 1;
                }
                ret n * fact(n - 1);
            }

            fn main() -> i64 {
                let o: Outer = Outer { inner: Inner { val: LIMIT } };
                o.inner.val = o.inner.val + 1;
                let arr: [u8; 4] = [1, 2, 3, 4];
                let rep: [u8; 16] = [5; 16];
                let s1: Slice<u8> = slice.from_array(arr, 0, 4);
                let s2: Slice<u8> = slice.sub(s1, 1, 3);
                let s_str: Slice<u8> = slice.from_str(GREETING);

                io.write_str(GREETING);
                io.write_slice(1, s_str);
                io.write(1, str.ptr(GREETING), str.len(GREETING));
                io.print_i64(fact(5));
                io.println("done");

                let buf: i64 = mem.alloc(4096);
                mem.store_u8(buf, 0, rep[0]);
                let heap_slice: Slice<u8> = slice.from_buf(buf, 0, 1);
                let total: i64 = sum_slice(s2, o.inner.val)
                    + slice.load_u8(heap_slice, 0)
                    + many_args(1, 2, 3, s2, 4);
                mem.free(buf, 4096);

                let status_val: i64 = match o.code {
                    Status::Ok => 1,
                    Status::Created => 2,
                    _ => 0
                };
                let bits: i64 = ((total << 1) >> 1) ^ 0x0F;
                let ok: bool = (bits > 0) && (status_val == 1 || false);
                if ok {
                    ret total & 255;
                }
                ret 0;
            }
        "#;
    let prog = parse(src);
    let pe = compile_to_pe64_bytes(&prog).expect("complex program compile failed");
    let imports = parse_pe_imports(&pe);
    assert_eq!(
        imports,
        vec![(
            "KERNEL32.dll".to_string(),
            vec![
                "ExitProcess".to_string(),
                "GetStdHandle".to_string(),
                "WriteFile".to_string(),
                "VirtualAlloc".to_string(),
                "VirtualFree".to_string(),
                "GetLastError".to_string(),
                "GetConsoleMode".to_string(),
            ]
        )]
    );
    assert!(
        !imports[0].1.iter().any(|s| s == "QueryPerformanceCounter"),
        "QueryPerformanceCounter must only be imported when clock.now_ns is called"
    );

    let pe2 = compile_to_pe64_bytes(&prog).expect("second complex compile failed");
    assert_eq!(sha256(&pe), sha256(&pe2));

    let path = write_image(&prog, &pe);
    let obj_stdout = objdump::inspect(&path, "-p");
    fs::remove_file(path).unwrap();
    assert!(
        obj_stdout.contains("KERNEL32.dll"),
        "objdump missing KERNEL32.dll"
    );
    assert!(
        obj_stdout.contains("ExitProcess"),
        "objdump missing ExitProcess"
    );
    assert!(
        obj_stdout.contains("WriteFile"),
        "objdump missing WriteFile"
    );
    assert!(
        obj_stdout.contains("VirtualAlloc"),
        "objdump missing VirtualAlloc"
    );
    assert!(
        obj_stdout.contains("VirtualFree"),
        "objdump missing VirtualFree"
    );
}

#[test]
fn test_clock_import_conditional_and_linux_hw_fail_closed() {
    let clock_prog = parse("fn main() -> i64 { let t: i64 = clock.now_ns(); ret t & 255; }");
    let pe = compile_to_pe64_bytes(&clock_prog).expect("clock compile failed");
    let imports = parse_pe_imports(&pe);
    assert_eq!(
        imports,
        vec![(
            "KERNEL32.dll".to_string(),
            vec![
                "ExitProcess".to_string(),
                "QueryPerformanceFrequency".to_string(),
                "QueryPerformanceCounter".to_string(),
            ]
        )]
    );

    let os_prog = parse("fn main() -> i64 { ret os.argc(); }");
    let pe = compile_to_pe64_bytes(&os_prog).unwrap();
    assert_eq!(
        parse_pe_imports(&pe),
        vec![
            (
                "KERNEL32.dll".into(),
                vec![
                    "GetCommandLineW".into(),
                    "LocalFree".into(),
                    "ExitProcess".into()
                ]
            ),
            ("SHELL32.dll".into(), vec!["CommandLineToArgvW".into()]),
        ]
    );

    let hw_out_prog = parse("fn main() -> i64 { hw.out(96, 1); ret 0; }");
    let err_hw_out = compile_to_pe64_bytes(&hw_out_prog).unwrap_err();
    assert!(
        err_hw_out.contains("hw.out"),
        "unexpected error: {}",
        err_hw_out
    );

    let forbidden_kinds = [
        (IntrinsicKind::OsExecSh, "os.exec_sh"),
        (IntrinsicKind::OsSyscall6, "os.syscall6"),
        (IntrinsicKind::HwOut, "hw.out"),
        (IntrinsicKind::HwIn, "hw.in"),
    ];
    for (kind, expected_name) in forbidden_kinds {
        let mut fn_index = BTreeMap::new();
        fn_index.insert("main".to_string(), FuncId(0));
        let module = IrModule {
            functions: vec![IrFunc {
                id: FuncId(0),
                name: "main".to_string(),
                is_pub: true,
                crate_name: "main".to_string(),
                params: Vec::new(),
                ret_ty: IrRetTy::Scalar(IrType::I64),
                slots: Vec::new(),
                blocks: vec![BasicBlock {
                    id: BlockId(0),
                    params: Vec::new(),
                    insts: Vec::new(),
                    term: Terminator::Return {
                        val: None,
                        len: None,
                    },
                }],
                value_types: Vec::new(),
                leaf_const_ret: Some(0),
                is_extern_c: false,
                export_name: None,
            }],
            fn_index,
            entry: Some(FuncId(0)),
            strings: Vec::new(),
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::from([kind]),
            externs: Vec::new(),
        };
        let err = CodegenPe64::compile_module(&module).unwrap_err();
        assert!(
            err.contains(expected_name),
            "expected '{}' in error for {:?}, got: {}",
            expected_name,
            kind,
            err
        );
    }

    let no_main = parse("fn helper() -> i64 { ret 1; }");
    let err3 = compile_to_pe64_bytes(&no_main).unwrap_err();
    assert!(err3.contains("main"), "unexpected error: {}", err3);
}

#[test]
fn test_sat_sub_preserves_rflags_and_alloc_only_omits_virtual_free() {
    let sat_src = r#"
            extern "C" fn f(x: i64, y: i64) -> i64 {
                let a: i64 = sat_sub(x, y);
                let b: i64 = sat_sub(x, y + 1);
                ret a + b;
            }
            fn main() -> i64 {
                ret f(3, 5);
            }
        "#;
    let sat_prog = parse(sat_src);
    let sat_pe = compile_to_pe64_bytes(&sat_prog).expect("sat_sub pe64 compile failed");
    let text = &sat_pe[0x200..0x400];

    let expected_sat_sub = [
        0x48u8, 0x29, 0xc8, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4c, 0xc1,
    ];
    let forbidden_xor_ecx = [0x48u8, 0x29, 0xc8, 0x31, 0xc9];
    let forbidden_xor_eax = [0x48u8, 0x29, 0xc1, 0x31, 0xc0];

    assert!(
        text.windows(expected_sat_sub.len())
            .any(|w| w == expected_sat_sub),
        "pe64 sat_sub must emit `sub rax, rcx; mov ecx, 0; cmovl rax, rcx`"
    );
    assert!(
        !text
            .windows(forbidden_xor_ecx.len())
            .any(|w| w == forbidden_xor_ecx),
        "pe64 sat_sub must NOT emit `xor ecx, ecx` (clobbers RFLAGS!)"
    );
    assert!(
        !text
            .windows(forbidden_xor_eax.len())
            .any(|w| w == forbidden_xor_eax),
        "pe64 sat_sub must NOT emit `xor eax, eax` (clobbers RFLAGS!)"
    );

    let alloc_only_prog = parse("fn main() -> i64 { let p: i64 = mem.alloc(4096); ret p & 1; }");
    let alloc_pe = compile_to_pe64_bytes(&alloc_only_prog).expect("alloc-only compile failed");
    let imports = parse_pe_imports(&alloc_pe);
    assert_eq!(
        imports,
        vec![(
            "KERNEL32.dll".to_string(),
            vec!["ExitProcess".to_string(), "VirtualAlloc".to_string()]
        )],
        "mem.alloc without mem.free must NOT import VirtualFree"
    );
}

fn one_block_module(value_types: Vec<IrType>, insts: Vec<Inst>) -> IrModule {
    let func = IrFunc {
        id: FuncId(0),
        name: "main".to_string(),
        is_pub: true,
        crate_name: "main".to_string(),
        params: Vec::new(),
        ret_ty: IrRetTy::Scalar(IrType::I64),
        slots: Vec::new(),
        blocks: vec![BasicBlock {
            id: BlockId(0),
            params: Vec::new(),
            insts,
            term: Terminator::Return {
                val: None,
                len: None,
            },
        }],
        value_types,
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    };
    IrModule {
        functions: vec![func],
        fn_index: BTreeMap::from([("main".to_string(), FuncId(0))]),
        entry: Some(FuncId(0)),
        strings: Vec::new(),
        layouts: TypeLayouts::default(),
        consts: ConstEnv::default(),
        used_intrinsics: BTreeSet::new(),
        externs: Vec::new(),
    }
}

include!("tests/lowering.rs");
