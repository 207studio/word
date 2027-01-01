use super::*;
use crate::macho64::{compile_to_macho_arm64, compile_to_macho_arm64_bytes, ApplePlatform};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use word_ast::ast::*;
use word_c_abi::c_header::generate_c_header;

static TMP_ID: AtomicU64 = AtomicU64::new(0);

#[test]
fn stack_probe_encodings_and_boundary() {
    let words = |bytes| {
        let mut emitter = CodegenAArch64::new();
        emitter.emit_sp_sub(bytes);
        emitter
            .code
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect::<Vec<_>>()
    };
    assert!(words(0).is_empty());
    assert_eq!(words(4080), [enc_sub_imm(SP, SP, 4080, false)]);
    assert_eq!(words(4096), [0xd14007ff]);
    let probe = [0xd14007ff, 0xf90003ff, 0xf10005ef, 0x54ffffa1];
    for pages in [2, 4, 16, 64] {
        let mut expected = vec![enc_movz(X15, pages, 0)];
        expected.extend(probe);
        assert_eq!(words(u32::from(pages) * 4096), expected);
    }
    let mut expected = vec![enc_movz(X15, 1, 0)];
    expected.extend(probe);
    expected.extend([enc_sub_imm(SP, SP, 80, false), 0xf90003ff]);
    assert_eq!(words(4176), expected);
    let giant = words(150_994_944 * 8);
    assert_eq!(
        &giant[..2],
        &[enc_movz(X15, 0x8000, 0), enc_movk(X15, 4, 1)]
    );
    assert_eq!(&giant[2..], &probe);
}

fn temp_path(suffix: &str) -> String {
    let id = TMP_ID.fetch_add(1, Ordering::Relaxed);
    format!(
        "/tmp/word_arm64_test_{}_{}{}",
        std::process::id(),
        id,
        suffix
    )
}

fn sp() -> Span {
    Span::new(1, 1)
}

fn ex(kind: ExprKind) -> Expr {
    Expr { kind, span: sp() }
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { kind, span: sp() }
}

fn int(v: i64) -> Expr {
    ex(ExprKind::Int(v))
}

fn var(name: &str) -> Expr {
    ex(ExprKind::Var(name.to_string()))
}

fn str_lit(s: &str) -> Expr {
    ex(ExprKind::Str(s.to_string()))
}

fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
    ex(ExprKind::BinOp(op, Box::new(l), Box::new(r)))
}

fn call(callee: &str, args: Vec<Expr>) -> Expr {
    ex(ExprKind::Call {
        type_args: Vec::new(),
        callee: callee.to_string(),
        args,
    })
}

fn field(base: Expr, name: &str) -> Expr {
    ex(ExprKind::FieldAccess(Box::new(base), name.to_string()))
}

fn index(arr: Expr, idx: Expr) -> Expr {
    ex(ExprKind::Index(Box::new(arr), Box::new(idx)))
}

fn param(name: &str, ty: Type) -> Param {
    Param {
        name: name.to_string(),
        ownership: Ownership::Copy,
        ty,
        refinement: None,
        span: sp(),
    }
}

fn func(is_pub: bool, name: &str, params: Vec<Param>, ret_ty: Type, body: Vec<Stmt>) -> FnDecl {
    FnDecl {
        ret_ownership: Ownership::Copy,
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_lemma: false,
        is_ghost: false,
        is_extern_c: false,
        is_pub,
        crate_name: "main".to_string(),
        name: name.to_string(),
        params,
        ret_ty,
        ret_refinement: None,
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        body,
        span: sp(),
    }
}

fn empty_prog(functions: Vec<FnDecl>) -> Program {
    Program {
        drops: Vec::new(),
        extern_fns: Vec::new(),
        dispatch_tables: Default::default(),
        imports: Vec::new(),
        uses: Vec::new(),
        consts: Vec::new(),
        resources: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        type_aliases: Vec::new(),
        ifaces: Vec::new(),
        iface_impls: Vec::new(),
        functions,
    }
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
        for (slot, val) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(val);
        }
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

#[test]
fn test_aarch64_instruction_encodings() {
    assert_eq!(enc_movz(X0, 42, 0), 0xD280_0540);
    assert_eq!(enc_movn(X4, 0, 0), 0x9280_0004);
    assert_eq!(enc_movk(X0, 0x1234, 1), 0xF2A2_4680);
    assert_eq!(enc_stp_pre(FP, LR, SP, -2), 0xA9BF_7BFD);
    assert_eq!(enc_ldp_post(FP, LR, SP, 2), 0xA8C1_7BFD);
    assert_eq!(enc_mov_sp(FP, SP), 0x9100_03FD);
    assert_eq!(enc_mov_sp(SP, FP), 0x9100_03BF);
    assert_eq!(enc_add_reg(X0, X0, X1), 0x8B01_0000);
    assert_eq!(enc_sub_reg(X0, X9, X0), 0xCB00_0120);
    assert_eq!(enc_mul(X0, X9, X0), 0x9B00_7D20);
    assert_eq!(enc_sdiv(X0, X9, X0), 0x9AC0_0D20);
    assert_eq!(enc_udiv(X14, X0, X13), 0x9ACD_080E);
    assert_eq!(enc_msub(X0, X11, X0, X9), 0x9B00_A560);
    assert_eq!(enc_and(X0, X9, X0), 0x8A00_0120);
    assert_eq!(enc_orr(X0, X9, X0), 0xAA00_0120);
    assert_eq!(enc_eor(X0, X9, X0), 0xCA00_0120);
    assert_eq!(enc_asrv(X0, X9, X0), 0x9AC0_2920);
    assert_eq!(enc_lsrv(X0, X9, X0), 0x9AC0_2520);
    assert_eq!(enc_lslv(X0, X9, X0), 0x9AC0_2120);
    assert_eq!(enc_lsl_imm(X0, X0, 3), 0xD37D_F000);
    assert_eq!(enc_and_u8(X0, X0), 0x9240_1C00);
    assert_eq!(enc_cmp_reg(X9, X0), 0xEB00_013F);
    assert_eq!(enc_cset(X0, COND_EQ), 0x9A9F_17E0);
    assert_eq!(enc_cset(X0, COND_LT), 0x9A9F_A7E0);
    assert_eq!(enc_csel(X0, X9, X0, COND_LE), 0x9A80_D120);
    assert_eq!(enc_push_16(X0), 0xF81F_0FE0);
    assert_eq!(enc_pop_16(X9), 0xF841_07E9);
    assert_eq!(enc_ldr_reg(X0, X9, X0, true), 0xF860_7920);
    assert_eq!(enc_str_reg(X0, X10, X9, true), 0xF829_7940);
    assert_eq!(enc_ldrb_reg(X0, X9, X0), 0x3860_6920);
    assert_eq!(enc_strb_reg(X0, X10, X9), 0x3829_6940);
    assert_eq!(enc_adds_imm(XZR, X0, 4095, false), 0xB13F_FC1F);
    assert_eq!(enc_add_ext_uxtx(SP, SP, X15), 0x8B2F_63FF);
    assert_eq!(enc_sub_ext_uxtx(SP, SP, X15), 0xCB2F_63FF);
    assert_eq!(enc_mrs_cntvct_el0(X0), 0xD53B_E040);
    assert_eq!(enc_ret(), 0xD65F_03C0);
    assert_eq!(enc_brk(0), 0xD420_0000);
    assert_eq!(enc_svc0(), 0xD400_0001);
    assert_eq!(enc_adr(X0, 16), 0x1000_0080);
    assert_eq!(enc_adrp(X0, 0), 0x9000_0000);
}

#[test]
fn test_minimal_elf_arm64_size_and_file_readelf() {
    let prog = empty_prog(vec![func(
        true,
        "main",
        vec![],
        Type::I64,
        vec![st(StmtKind::Return(int(42)))],
    )]);

    let bytes = compile_to_elf_arm64_bytes(&prog).expect("compile minimal elf arm64");
    assert!(
        bytes.len() <= 196,
        "Minimal ELF64-ARM64 binary must be <= 196 bytes, got {} bytes",
        bytes.len()
    );
    assert_eq!(&bytes[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), ET_DYN);
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), EM_AARCH64);

    let path = temp_path("_min_arm64");
    compile_to_elf_arm64(&prog, &path).expect("write elf arm64");

    if std::path::Path::new("/usr/bin/file").exists() {
        let file_out = Command::new("/usr/bin/file")
            .arg(&path)
            .output()
            .expect("run /usr/bin/file");
        let file_stdout = String::from_utf8_lossy(&file_out.stdout);
        assert!(
            file_stdout.contains("ELF 64-bit LSB")
                && (file_stdout.contains("ARM aarch64") || file_stdout.contains("aarch64")),
            "Unexpected /usr/bin/file output: {}",
            file_stdout
        );
    }

    if std::path::Path::new("/usr/bin/readelf").exists() {
        let readelf_out = Command::new("/usr/bin/readelf")
            .args(["-h", &path])
            .output()
            .expect("run /usr/bin/readelf -h");
        let readelf_stdout = String::from_utf8_lossy(&readelf_out.stdout);
        assert!(
            readelf_stdout.contains("AArch64"),
            "readelf -h missing AArch64: {}",
            readelf_stdout
        );
        assert!(
            readelf_stdout.contains("DYN"),
            "readelf -h missing DYN (PIE): {}",
            readelf_stdout
        );
    }

    let _ = fs::remove_file(&path);
}

#[test]
fn test_minimal_macho64_macos_and_ios_size_format_and_symbols() {
    let prog = empty_prog(vec![func(
        true,
        "add",
        vec![param("a", Type::I64), param("b", Type::I64)],
        Type::I64,
        vec![st(StmtKind::Return(bin(BinOp::Add, var("a"), var("b"))))],
    )]);

    for (platform, expected_plat_id, expected_minos) in [
        (ApplePlatform::MacOS, 1u32, 14u32 << 16),
        (ApplePlatform::IOS, 2u32, 17u32 << 16),
    ] {
        let bytes =
            compile_to_macho_arm64_bytes(&prog, platform).expect("compile minimal macho64 arm64");
        assert!(
            bytes.len() <= 264,
            "Minimal Mach-O 64 .o must be <= 264 bytes, got {} bytes",
            bytes.len()
        );

        assert_eq!(
            u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
            0xFEED_FACF
        );
        assert_eq!(
            u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
            0x0100_000C
        );
        assert_eq!(u32::from_le_bytes(bytes[12..16].try_into().unwrap()), 1);
        assert_eq!(
            u32::from_le_bytes(bytes[24..28].try_into().unwrap()),
            0,
            "Mach-O 64 header flags must be 0 (no MH_SUBSECTIONS_VIA_SYMBOLS)"
        );

        let ncmds = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        assert_eq!(ncmds, 3);
        let mut off = 32usize;
        let mut found_build_ver = false;
        let mut found_add_sym = false;

        for _ in 0..ncmds {
            let cmd = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
            let cmdsize = u32::from_le_bytes(bytes[off + 4..off + 8].try_into().unwrap()) as usize;
            if cmd == 0x32 {
                let plat = u32::from_le_bytes(bytes[off + 8..off + 12].try_into().unwrap());
                let minos = u32::from_le_bytes(bytes[off + 12..off + 16].try_into().unwrap());
                assert_eq!(plat, expected_plat_id);
                assert_eq!(minos, expected_minos);
                found_build_ver = true;
            } else if cmd == 0x02 {
                let symoff =
                    u32::from_le_bytes(bytes[off + 8..off + 12].try_into().unwrap()) as usize;
                let nsyms =
                    u32::from_le_bytes(bytes[off + 12..off + 16].try_into().unwrap()) as usize;
                let stroff =
                    u32::from_le_bytes(bytes[off + 16..off + 20].try_into().unwrap()) as usize;
                for i in 0..nsyms {
                    let s = symoff + i * 16;
                    let strx = u32::from_le_bytes(bytes[s..s + 4].try_into().unwrap()) as usize;
                    let n_type = bytes[s + 4];
                    let n_sect = bytes[s + 5];
                    let name_end = bytes[stroff + strx..].iter().position(|&b| b == 0).unwrap();
                    let sym_name =
                        std::str::from_utf8(&bytes[stroff + strx..stroff + strx + name_end])
                            .unwrap();
                    if sym_name == "_add" {
                        assert_eq!(n_type, 0x0F);
                        assert_eq!(n_sect, 1);
                        found_add_sym = true;
                    }
                }
            }
            off += cmdsize;
        }
        assert!(found_build_ver, "LC_BUILD_VERSION missing");
        assert!(found_add_sym, "LC_SYMTAB missing exported _add symbol");

        let path = temp_path(match platform {
            ApplePlatform::MacOS => "_macos.o",
            ApplePlatform::IOS => "_ios.o",
        });
        compile_to_macho_arm64(&prog, platform, &path).expect("write macho64");
        if std::path::Path::new("/usr/bin/file").exists() {
            let file_out = Command::new("/usr/bin/file")
                .arg(&path)
                .output()
                .expect("run /usr/bin/file");
            let file_stdout = String::from_utf8_lossy(&file_out.stdout);
            assert!(
                file_stdout.contains("Mach-O 64-bit")
                    && file_stdout.contains("arm64")
                    && file_stdout.contains("object"),
                "Unexpected /usr/bin/file output for Mach-O: {}",
                file_stdout
            );
        }
        let _ = fs::remove_file(&path);
    }
}

#[test]
fn test_apple_macho_lowers_os_calls_and_rejects_hw_fail_closed() {
    let returning = |e| {
        empty_prog(vec![func(
            true,
            "probe",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(e))],
        )])
    };
    for platform in [ApplePlatform::MacOS, ApplePlatform::IOS] {
        for (lowered, symbol) in [
            (call("io.println", vec![int(1)]), "_write\0"),
            (call("io.write_str", vec![str_lit("hi")]), "_write\0"),
            (call("clock.now_ns", vec![]), "_clock_gettime_nsec_np\0"),
            (call("mem.alloc", vec![int(64)]), "_calloc\0"),
            (
                call("mem.realloc", vec![int(8), int(8), int(32)]),
                "_realloc\0",
            ),
            (call("os.argc", vec![]), "__NSGetArgc\0"),
        ] {
            let obj = compile_to_macho_arm64_bytes(&returning(lowered), platform)
                .expect("libSystem lowering");
            assert!(
                obj.windows(symbol.len()).any(|w| w == symbol.as_bytes()),
                "missing undefined symbol {symbol}"
            );
        }
        for forbidden_call in [
            call("hw.out", vec![int(0x3f8), int(1)]),
            call("hw.in", vec![int(0x3f8)]),
        ] {
            let err = compile_to_macho_arm64_bytes(&returning(forbidden_call), platform)
                .expect_err("hardware intrinsic must fail closed");
            assert!(err.contains("E_TARGET_UNSUPPORTED"), "{err}");
        }
    }
}

#[test]
fn test_elf_arm64_syscalls_and_stack_spill_args() {
    let mut many_params = Vec::new();
    let mut sum_expr = int(0);
    for i in 0..10 {
        let name = format!("p{}", i);
        many_params.push(param(&name, Type::I64));
        sum_expr = bin(BinOp::Add, sum_expr, var(&name));
    }
    let prog = empty_prog(vec![
        func(
            false,
            "sum10",
            many_params,
            Type::I64,
            vec![st(StmtKind::Return(sum_expr))],
        ),
        func(
            true,
            "main",
            vec![],
            Type::I64,
            vec![
                st(StmtKind::Let {
                    name: "buf".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::I64,
                    refinement: None,
                    value: call("mem.alloc", vec![int(4096)]),
                }),
                st(StmtKind::Let {
                    name: "t".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::I64,
                    refinement: None,
                    value: call("clock.now_ns", vec![]),
                }),
                st(StmtKind::Expr(call("io.println", vec![var("t")]))),
                st(StmtKind::Expr(call(
                    "mem.free",
                    vec![var("buf"), int(4096)],
                ))),
                st(StmtKind::Return(call("sum10", (1..=10).map(int).collect()))),
            ],
        ),
    ]);

    let bytes = compile_to_elf_arm64_bytes(&prog).expect("compile syscalls + 10-arg elf");
    assert!(bytes.len() > 256);
    assert_eq!(&bytes[0..4], b"\x7fELF");

    let hw_prog = empty_prog(vec![func(
        true,
        "main",
        vec![],
        Type::I64,
        vec![st(StmtKind::Return(call("hw.in", vec![int(0x3f8)])))],
    )]);
    assert!(
        compile_to_elf_arm64_bytes(&hw_prog).is_err(),
        "ELF ARM64 must reject hw.in cleanly"
    );
}

#[test]
fn test_aarch64_bool_param_abi_normalization() {
    let decode_words = |code: &[u8]| -> Vec<u32> {
        assert_eq!(code.len() % 4, 0);
        code.as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect()
    };

    let leaf_prog = empty_prog(vec![func(
        true,
        "leaf_bool",
        vec![param("flag", Type::Bool)],
        Type::Bool,
        vec![st(StmtKind::Return(var("flag")))],
    )]);
    let leaf_art = compile_to_object_artifact(&leaf_prog).expect("leaf_bool compile");
    let leaf_words = decode_words(&leaf_art.code);
    let expected_x0_norm = [
        enc_and_u8(X0, X0),
        enc_cmp_imm(X0, 0),
        enc_cset(X0, COND_NE),
    ];
    assert!(
        leaf_words.windows(3).any(|w| w == expected_x0_norm),
        "leaf bool param must emit `and x0, x0, #0xff; cmp x0, #0; cset x0, ne`, got {:08x?}",
        leaf_words
    );

    let leaf_eq_prog = empty_prog(vec![func(
        true,
        "bool_eq",
        vec![param("a", Type::Bool), param("b", Type::Bool)],
        Type::Bool,
        vec![st(StmtKind::Return(bin(BinOp::Eq, var("a"), var("b"))))],
    )]);
    let leaf_eq_art = compile_to_object_artifact(&leaf_eq_prog).expect("bool_eq compile");
    let leaf_eq_words = decode_words(&leaf_eq_art.code);
    let expected_x9_norm = [
        enc_and_u8(X9, X9),
        enc_cmp_imm(X9, 0),
        enc_cset(X9, COND_NE),
    ];
    let expected_x10_norm = [
        enc_and_u8(X10, X10),
        enc_cmp_imm(X10, 0),
        enc_cset(X10, COND_NE),
    ];
    assert!(
        leaf_eq_words.windows(3).any(|w| w == expected_x9_norm),
        "leaf binop lhs bool param must normalize via 0xff mask + cset"
    );
    assert!(
        leaf_eq_words.windows(3).any(|w| w == expected_x10_norm),
        "leaf binop rhs bool param must normalize via 0xff mask + cset"
    );

    let mut params = vec![param("b0", Type::Bool)];
    for i in 1..8 {
        params.push(param(&format!("p{}", i), Type::I64));
    }
    params.push(param("b8_stack", Type::Bool));
    params.push(param("u9_stack", Type::U8));
    let frame_prog = empty_prog(vec![func(
        true,
        "many_bools",
        params,
        Type::I64,
        vec![
            st(StmtKind::Let {
                name: "r".to_string(),
                ownership: Ownership::Copy,
                ty: Type::I64,
                refinement: None,
                value: bin(
                    BinOp::Add,
                    bin(BinOp::Add, var("b0"), var("b8_stack")),
                    var("u9_stack"),
                ),
            }),
            st(StmtKind::Return(var("r"))),
        ],
    )]);
    let frame_art = compile_to_object_artifact(&frame_prog).expect("many_bools compile");
    let frame_words = decode_words(&frame_art.code);
    assert!(
        frame_words.windows(3).any(|w| w == expected_x0_norm),
        "register bool param (x0) must emit `and x0, x0, #0xff; cmp x0, #0; cset x0, ne`"
    );
    assert!(
        frame_words.windows(3).any(|w| w == expected_x9_norm),
        "stack-spilled bool param (loaded into x9) must emit `and x9, x9, #0xff; cmp x9, #0; cset x9, ne`"
    );
    assert!(
        !frame_words.contains(&enc_str_uimm(X9, FP, 2)),
        "stack-spilled bool param must NOT overwrite caller stack slot [FP + 16]"
    );
    assert!(
        !frame_words.contains(&enc_str_uimm(X9, FP, 3)),
        "stack-spilled u8 param must NOT overwrite caller stack slot [FP + 24]"
    );
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn test_native_macos_arm64_link_and_exec_end_to_end() {
    let src = r#"
        struct Pair { a: i64 = 10, b: i64 = 32 }
        enum Msg {
            Data(Slice<u8>) = 1,
            Num(i64) = 2
        }

        pub fn make_pair(x: i64, y: i64) -> Pair {
            ret Pair { a: x, b: y };
        }

        pub fn make_msg(k: i64) -> Msg {
            if k == 1 { ret Msg::Data("WORD"); }
            ret Msg::Num(99);
        }

        pub fn sum10(p0: i64, p1: i64, p2: i64, p3: i64, p4: i64, p5: i64, p6: i64, p7: i64, p8: i64, p9: i64) -> i64 {
            ret p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9;
        }

        pub fn all_ops(a: i64, b: i64, flag: bool) -> i64 {
            let arith: i64 = (a / b) + (a % b);
            let bits: i64 = ((a & b) | (1 << 3)) ^ (32 >> 2);
            let mm: i64 = min(a, b) + max(a, b);
            let wrap: i64 = wrapping_add(wrapping_sub(10, 3), wrapping_mul(2, 4));
            let sc: bool = (!flag) && (a == 23 || (1 / 0) == 0);
            if sc { ret arith + bits + mm + wrap; }
            ret -1;
        }

        pub fn straddle_slice(p0: i64, p1: i64, p2: i64, p3: i64, p4: i64, p5: i64, p6: i64, s: Slice<u8>, p7: i64) -> Slice<u8> {
            ret slice.sub(s, p0, p7);
        }

        pub fn large_frame_and_ops(x: i64, y: i64) -> i64 {
            let big: [u8; 5000] = [3; 5000];
            big[4999] = 7;
            let p: Pair = make_pair(x, y);
            let m: Msg = make_msg(1);
            let mlen: i64 = match m {
                Msg::Data(d) => d.len,
                _ => 0
            };
            let s10: i64 = sum10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
            let sat: i64 = sat_sub(-9223372036854775807 - 1, 1) + sat_sub(10, 3);
            ret p.a + p.b + big[0] + big[4999] + mlen + s10 + sat;
        }
    "#;
    let tokens = word_parse::lexer::tokenize(src).expect("tokenize");
    let mut parser = word_parse::parser::Parser::new(tokens);
    let prog = parser.parse_program().expect("parse");

    let obj_path = temp_path("_e2e.o");
    let hdr_path = temp_path("_e2e.h");
    let drv_path = temp_path("_e2e_drv.c");
    let bin_path = temp_path("_e2e_bin");

    compile_to_macho_arm64(&prog, ApplePlatform::MacOS, &obj_path).expect("compile macho");
    let hdr = generate_c_header(&prog, "e2e_h");
    fs::write(&hdr_path, &hdr).expect("write hdr");
    fs::write(
        &drv_path,
        format!(
            "#include <stdio.h>\n#include <string.h>\n#include \"{}\"\nint main(void) {{\n  Pair out = {{0, 0}};\n  Pair* p = make_pair(&out, 11, 22);\n  if (p != &out || out.a != 11 || out.b != 22) return 1;\n  int64_t r = large_frame_and_ops(10, 20);\n  if (r != 106) {{ fprintf(stderr, \"got %lld\\n\", (long long)r); return 2; }}\n  int64_t ops = all_ops(23, 5, false);\n  if (ops != 55) {{ fprintf(stderr, \"ops got %lld\\n\", (long long)ops); return 3; }}\n  const char* msg = \"ABCDEF\";\n  word_slice_t in_s = {{ msg, 6 }};\n  word_slice_t sub = straddle_slice(1, 0, 0, 0, 0, 0, 0, in_s, 5);\n  if (sub.len != 4 || memcmp(sub.ptr, \"BCDE\", 4) != 0) return 4;\n  return 0;\n}}\n",
            hdr_path
        ),
    )
    .expect("write driver");

    let cc_out = Command::new("/usr/bin/cc")
        .args(["-std=c11", &drv_path, &obj_path, "-o", &bin_path])
        .output()
        .expect("link with cc");
    assert!(
        cc_out.status.success(),
        "cc link failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&bin_path).output().expect("exec native arm64");
    let _ = fs::remove_file(&obj_path);
    let _ = fs::remove_file(&hdr_path);
    let _ = fs::remove_file(&drv_path);
    let _ = fs::remove_file(&bin_path);
    assert!(
        run_out.status.success(),
        "native ARM64 execution failed (exit {:?}): {}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn test_elf_arm64_compiles_os_examples() {
    for path in [
        "../../examples/http_loopback_demo.word",
        "../../examples/v2_1_showcase.word",
    ] {
        let src = fs::read_to_string(path).expect(path);
        let tokens = word_parse::lexer::tokenize(&src).expect("tokenize");
        let mut parser = word_parse::parser::Parser::new(tokens);
        let prog = parser.parse_program().expect("parse");
        let elf1 = compile_to_elf_arm64_bytes(&prog)
            .unwrap_or_else(|e| panic!("failed elf arm64 compile {}: {}", path, e));
        let elf2 = compile_to_elf_arm64_bytes(&prog).expect("run 2");
        assert_eq!(&elf1[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([elf1[18], elf1[19]]), EM_AARCH64);
        assert_eq!(
            sha256(&elf1),
            sha256(&elf2),
            "determinism failed for {}",
            path
        );
    }
}

include!("tests/determinism.rs");
