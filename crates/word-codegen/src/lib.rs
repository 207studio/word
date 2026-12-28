pub mod size;
pub use word_c_abi::{c_header, pal};
pub use word_codegen_aarch64 as aarch64;
pub use word_codegen_aarch64::macho64;
pub use word_codegen_pe64 as pe64;
pub use word_codegen_wasm as wasm;
pub use word_codegen_x64 as x64;
pub use word_ir as ir;

pub enum Artifact {
    Bytes(Vec<u8>),
    MachODebug(Box<macho64::MachODebugObject>),
}

impl Artifact {
    pub fn into_bytes(self) -> Vec<u8> {
        match self {
            Self::Bytes(bytes) => bytes,
            Self::MachODebug(object) => object.bytes,
        }
    }
}

pub fn compile_ir_with_debug(
    module: &word_ir::ir::IrModule,
    target: &str,
    debug: &word_ir::debug::DebugInfo<'_>,
) -> Result<Artifact, String> {
    match target {
        "linux-x64" => {
            x64::CodegenX64::compile_ir_to_elf_bytes_with_debug(module, debug).map(Artifact::Bytes)
        }
        "macos-arm64" => {
            let object = macho64::compile_ir_to_macho_arm64_debug(
                module,
                macho64::ApplePlatform::MacOS,
                debug,
            )?;
            Ok(Artifact::MachODebug(Box::new(object)))
        }
        _ => Err(format!(
            "debug information is unavailable for target '{target}'"
        )),
    }
}

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use word_ast::ast::Program;
use word_ir::IrModule;
use word_ir_lower::{compile_to_ir, compile_to_ir_with_opt, LowerOptions, OptLevel};

fn lower_executable(program: &Program) -> Result<IrModule, String> {
    compile_to_ir(program, LowerOptions::default())
}

fn lower_library(program: &Program) -> Result<IrModule, String> {
    compile_to_ir(
        program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )
}

fn write_bytes(path: &str, bytes: &[u8]) -> Result<usize, String> {
    fs::write(path, bytes).map_err(|e| format!("failed to write {path}: {e}"))?;
    Ok(bytes.len())
}

fn write_elf(path: &str, bytes: &[u8]) -> Result<usize, String> {
    let size = write_bytes(path, bytes)?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
    Ok(size)
}

pub fn compile_to_elf_bytes(program: &Program) -> Result<Vec<u8>, String> {
    x64::CodegenX64::compile_ir_to_elf_bytes(&lower_executable(program)?)
}

pub fn compile_to_elf(program: &Program, path: &str) -> Result<usize, String> {
    write_elf(path, &compile_to_elf_bytes(program)?)
}

pub fn compile_to_elf_object_bytes(program: &Program) -> Result<Vec<u8>, String> {
    x64::CodegenX64::compile_ir_to_elf_object_bytes(&lower_library(program)?)
}

pub fn compile_to_baremetal_bytes(program: &Program, load_addr: u64) -> Result<Vec<u8>, String> {
    compile_to_baremetal_bytes_with_opt(program, load_addr, OptLevel::Release)
}

pub fn compile_to_baremetal_bytes_with_opt(
    program: &Program,
    _load_addr: u64,
    opt: OptLevel,
) -> Result<Vec<u8>, String> {
    let module = compile_to_ir_with_opt(program, LowerOptions::default(), opt)?;
    x64::CodegenX64::compile_ir_to_baremetal_bytes_for_program(&module, program)
}

pub fn compile_to_baremetal(
    program: &Program,
    path: &str,
    load_addr: u64,
) -> Result<usize, String> {
    write_bytes(path, &compile_to_baremetal_bytes(program, load_addr)?)
}

pub fn compile_to_elf_arm64_bytes(program: &Program) -> Result<Vec<u8>, String> {
    aarch64::compile_ir_to_elf_arm64_bytes(&lower_executable(program)?)
}

pub fn compile_to_elf_arm64(program: &Program, path: &str) -> Result<(), String> {
    write_elf(path, &compile_to_elf_arm64_bytes(program)?)?;
    Ok(())
}

pub fn compile_to_object_artifact(program: &Program) -> Result<aarch64::Arm64Artifact, String> {
    aarch64::compile_ir_to_object_artifact(&lower_library(program)?)
}

pub fn compile_to_macho_arm64_bytes(
    program: &Program,
    platform: macho64::ApplePlatform,
) -> Result<Vec<u8>, String> {
    macho64::compile_ir_to_macho_arm64_bytes(&lower_library(program)?, platform)
}

pub fn compile_to_macho_arm64(
    program: &Program,
    platform: macho64::ApplePlatform,
    path: &str,
) -> Result<(), String> {
    write_bytes(path, &compile_to_macho_arm64_bytes(program, platform)?)?;
    Ok(())
}

pub fn compile_to_pe64_bytes(program: &Program) -> Result<Vec<u8>, String> {
    pe64::compile_ir_to_pe64_bytes(&lower_executable(program)?)
}

pub fn compile_to_pe64(program: &Program, path: &str) -> Result<(), String> {
    write_bytes(path, &compile_to_pe64_bytes(program)?)?;
    Ok(())
}

pub fn compile_to_wasm_bytes(program: &Program) -> Result<Vec<u8>, String> {
    wasm::validate_pal_source(program)?;
    wasm::CodegenWasm::compile_ir_to_wasm_bytes(&lower_library(program)?)
}

pub fn compile_to_wasm(program: &Program, path: &str) -> Result<usize, String> {
    write_bytes(path, &compile_to_wasm_bytes(program)?)
}

#[cfg(test)]
mod conformance;

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::Mutex;
    use word_ast::ast::*;
    use word_ir::layout::TypeLayouts;

    static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);
    static EXEC_LOCK: Mutex<()> = Mutex::new(());

    fn temp_path(suffix: &str) -> String {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        format!("/tmp/word_cg_test_{}_{}{}", std::process::id(), id, suffix)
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

    fn call(callee: &str, args: Vec<Expr>) -> Expr {
        ex(ExprKind::Call {
            type_args: Vec::new(),
            callee: callee.to_string(),
            args,
        })
    }

    fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
        ex(ExprKind::BinOp(op, Box::new(l), Box::new(r)))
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

    fn func(name: &str, params: Vec<Param>, ret_ty: Type, body: Vec<Stmt>) -> FnDecl {
        FnDecl {
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_lemma: false,
            is_ghost: false,
            is_extern_c: false,
            is_pub: true,
            crate_name: "main".to_string(),
            name: name.to_string(),
            params,
            ret_ty,
            ret_ownership: Ownership::Copy,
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

    /// Minimal zero-dependency SHA-256 for verifying bit-identical deterministic rebuilds.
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
            let vals = [a, b, c, d, e, f, g, hh];
            for i in 0..8 {
                h[i] = h[i].wrapping_add(vals[i]);
            }
        }
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
        }
        out
    }

    fn run_linux_x64(prog: &Program) -> (i32, String) {
        let _guard = EXEC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = format!("/tmp/word_codegen_test_{}_{}", std::process::id(), id);
            compile_to_elf(prog, &path).expect("compile_to_elf failed");
            let mut last_err = None;
            let mut output = None;
            for _ in 0..20 {
                match Command::new(&path).output() {
                    Ok(out) => {
                        output = Some(out);
                        break;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                        last_err = Some(e);
                        std::thread::sleep(std::time::Duration::from_millis(10));
                    }
                    Err(e) => {
                        let _ = std::fs::remove_file(&path);
                        panic!("failed to execute ELF: {:?}", e);
                    }
                }
            }
            let _ = std::fs::remove_file(&path);
            let output = output.unwrap_or_else(|| {
                panic!(
                    "failed to execute ELF after ETXTBSY retries: {:?}",
                    last_err
                )
            });
            let code = output.status.code().unwrap_or(-1);
            let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
            (code, stdout)
        }
        #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
        {
            let elf1 = compile_to_elf_bytes(prog).expect("compile_to_elf_bytes failed");
            let elf2 = compile_to_elf_bytes(prog).expect("compile_to_elf_bytes failed");
            assert_eq!(&elf1[0..4], b"\x7fELF", "x64 ELF magic mismatch");
            assert_eq!(sha256(&elf1), sha256(&elf2), "x64 ELF not deterministic");
            let ir = word_ir_lower::compile_to_ir(
                prog,
                word_ir_lower::LowerOptions {
                    keep_pub_exports: false,
                },
            )
            .expect("word-ir compile failed");
            let res = word_ir_interp::interpret_entry(&ir).expect("word-ir interpret_entry failed");
            let code = match res.ret {
                word_ir_interp::InterpVal::Scalar(v) => (v as u8) as i32,
                word_ir_interp::InterpVal::Unit => 0,
                _ => 0,
            };
            let stdout = String::from_utf8_lossy(&res.stdout).into_owned();
            (code, stdout)
        }
    }

    fn run_wasm32(prog: &Program) -> i64 {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = format!("/tmp/word_codegen_test_{}_{}.wasm", std::process::id(), id);
        compile_to_wasm(prog, &path).expect("compile_to_wasm failed");
        let script = format!(
            "const fs = require('fs'); const buf = fs.readFileSync({:?}); \
             WebAssembly.instantiate(buf).then(r => console.log(r.instance.exports.main().toString()));",
            path
        );
        let output = Command::new("node")
            .arg("-e")
            .arg(&script)
            .output()
            .expect("node must be available to execute wasm32 tests");
        let _ = std::fs::remove_file(&path);
        assert!(
            output.status.success(),
            "wasm execution failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        stdout.trim().parse::<i64>().expect("parse wasm i64 output")
    }

    #[test]
    fn test_minimal_binary_sizes_and_sha256_determinism() {
        let prog = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(int(42)))],
        )]);

        // Linux x64 Static PIE
        let elf1 = compile_to_elf_bytes(&prog).unwrap();
        let elf2 = compile_to_elf_bytes(&prog).unwrap();
        assert!(
            elf1.len() <= 210,
            "Linux PIE ret 42 bloated: {} bytes (must be <= 210)",
            elf1.len()
        );
        assert_eq!(sha256(&elf1), sha256(&elf2), "Linux PIE not bit-identical");

        // WASM32
        let wasm1 = compile_to_wasm_bytes(&prog).unwrap();
        let wasm2 = compile_to_wasm_bytes(&prog).unwrap();
        assert!(
            wasm1.len() <= 64,
            "WASM32 ret 42 bloated: {} bytes (must be <= 64)",
            wasm1.len()
        );
        assert_eq!(sha256(&wasm1), sha256(&wasm2), "WASM32 not bit-identical");

        // Bare-Metal x64
        let bm1 = compile_to_baremetal_bytes(&prog, 0x100000).unwrap();
        let bm2 = compile_to_baremetal_bytes(&prog, 0x100000).unwrap();
        assert!(
            bm1.len() <= 27,
            "Bare-Metal ret 42 bloated: {} bytes (must be <= 27)",
            bm1.len()
        );
        assert_eq!(sha256(&bm1), sha256(&bm2), "Bare-Metal not bit-identical");
        assert!(
            !bm1.windows(2).any(|w| w == [0x0f, 0x05]),
            "Bare-Metal binary must not contain syscall (0f 05)"
        );

        // Actually execute both Linux PIE and WASM32
        assert_eq!(run_linux_x64(&prog).0, 42);
        assert_eq!(run_wasm32(&prog), 42);
    }

    #[test]
    fn test_checked_const_folding_and_errors() {
        let mut prog = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(bin(
                BinOp::Add,
                var("B"),
                ex(ExprKind::BinOp(
                    BinOp::Add,
                    Box::new(var("FLAG")),
                    Box::new(var("BYTE")),
                )),
            )))],
        )]);
        prog.consts = vec![
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "B".to_string(),
                ty: Type::I64,
                value: bin(BinOp::Add, bin(BinOp::Mul, var("A"), int(3)), int(12)),
                span: sp(),
            },
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "A".to_string(),
                ty: Type::I64,
                value: int(10),
                span: sp(),
            },
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "FLAG".to_string(),
                ty: Type::Bool,
                value: bin(BinOp::Eq, var("B"), int(42)),
                span: sp(),
            },
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "BYTE".to_string(),
                ty: Type::U8,
                value: int(5),
                span: sp(),
            },
        ];
        // 42 + 1 + 5 = 48
        assert_eq!(run_linux_x64(&prog).0, 48);
        assert_eq!(run_wasm32(&prog), 48);

        // Overflow must error (NO silent wrapping!)
        let mut ovf = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(var("X")))],
        )]);
        ovf.consts.push(ConstDecl {
            is_pub: true,
            crate_name: "main".to_string(),
            name: "X".to_string(),
            ty: Type::I64,
            value: bin(BinOp::Add, int(i64::MAX), int(1)),
            span: sp(),
        });
        assert!(compile_to_elf_bytes(&ovf).is_err());
        assert!(compile_to_wasm_bytes(&ovf).is_err());

        // Shift >= 64 must error
        let mut shl = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(var("S")))],
        )]);
        shl.consts.push(ConstDecl {
            is_pub: true,
            crate_name: "main".to_string(),
            name: "S".to_string(),
            ty: Type::I64,
            value: bin(BinOp::Shl, int(1), int(64)),
            span: sp(),
        });
        assert!(compile_to_elf_bytes(&shl).is_err());
        assert!(compile_to_wasm_bytes(&shl).is_err());

        // Div by 0 must error
        let mut div0 = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(var("D")))],
        )]);
        div0.consts.push(ConstDecl {
            is_pub: true,
            crate_name: "main".to_string(),
            name: "D".to_string(),
            ty: Type::I64,
            value: bin(BinOp::Div, int(10), int(0)),
            span: sp(),
        });
        assert!(compile_to_elf_bytes(&div0).is_err());
        assert!(compile_to_wasm_bytes(&div0).is_err());

        // Cyclic const must error
        let mut cyc = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(var("C1")))],
        )]);
        cyc.consts = vec![
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "C1".to_string(),
                ty: Type::I64,
                value: var("C2"),
                span: sp(),
            },
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "C2".to_string(),
                ty: Type::I64,
                value: var("C1"),
                span: sp(),
            },
        ];
        assert!(compile_to_elf_bytes(&cyc).is_err());
        assert!(compile_to_wasm_bytes(&cyc).is_err());

        // Unresolved NamedArray and ArrayRepeatConst must error cleanly
        let named_arr = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![
                st(StmtKind::Let {
                    name: "a".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::NamedArray(Box::new(Type::U8), "N".to_string()),
                    refinement: None,
                    value: ex(ExprKind::ArrayRepeat(Box::new(int(0)), 4)),
                }),
                st(StmtKind::Return(int(0))),
            ],
        )]);
        assert!(compile_to_elf_bytes(&named_arr).is_err());
        assert!(compile_to_wasm_bytes(&named_arr).is_err());

        let rep_const = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![
                st(StmtKind::Let {
                    name: "a".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::Array(Box::new(Type::U8), 4),
                    refinement: None,
                    value: ex(ExprKind::ArrayRepeatConst(
                        Box::new(int(0)),
                        "N".to_string(),
                    )),
                }),
                st(StmtKind::Return(int(0))),
            ],
        )]);
        assert!(compile_to_elf_bytes(&rep_const).is_err());
        assert!(compile_to_wasm_bytes(&rep_const).is_err());
    }

    #[test]
    fn test_u8_arrays_repeat_and_masking() {
        let prog = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![
                // [u8; 16] initialized with repeat [7; 16] (> 8 => loop / rep stosb)
                st(StmtKind::Let {
                    name: "buf".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::Array(Box::new(Type::U8), 16),
                    refinement: None,
                    value: ex(ExprKind::ArrayRepeat(Box::new(int(7)), 16)),
                }),
                st(StmtKind::IndexAssign {
                    fields: Vec::new(),
                    array: "buf".to_string(),
                    index: int(3),
                    value: int(250),
                }),
                st(StmtKind::IndexAssign {
                    fields: Vec::new(),
                    array: "buf".to_string(),
                    index: int(4),
                    value: int(260), // low byte = 4
                }),
                // [i64; 12] initialized with repeat [3; 12]
                st(StmtKind::Let {
                    name: "nums".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::Array(Box::new(Type::I64), 12),
                    refinement: None,
                    value: ex(ExprKind::ArrayRepeat(Box::new(int(3)), 12)),
                }),
                // Scalar u8 masking: 300 & 0xff = 44
                st(StmtKind::Let {
                    name: "b".to_string(),
                    ownership: Ownership::Copy,
                    ty: Type::U8,
                    refinement: None,
                    value: bin(BinOp::Add, int(299), int(1)),
                }),
                // buf[0]=7, buf[3]=250 (verify zero-extension, not sign-extension!), buf[4]=4, buf[15]=7, nums[11]=3, b=44
                // sum = 7 + (250 - 200) + 4 + 7 + 3 + 44 = 115
                st(StmtKind::Return(bin(
                    BinOp::Add,
                    bin(
                        BinOp::Add,
                        index(var("buf"), int(0)),
                        bin(BinOp::Sub, index(var("buf"), int(3)), int(200)),
                    ),
                    bin(
                        BinOp::Add,
                        bin(
                            BinOp::Add,
                            index(var("buf"), int(4)),
                            index(var("buf"), int(15)),
                        ),
                        bin(BinOp::Add, index(var("nums"), int(11)), var("b")),
                    ),
                ))),
            ],
        )]);

        assert_eq!(run_linux_x64(&prog).0, 115);
        assert_eq!(run_wasm32(&prog), 115);
    }

    #[test]
    fn test_slices_from_str_array_buf_sub_and_fn_abi() {
        // Helper taking Slice<u8> and returning a sub-slice Slice<u8>
        let sub_fn = func(
            "tail",
            vec![param("s", Type::Slice(Box::new(Type::U8)))],
            Type::Slice(Box::new(Type::U8)),
            vec![st(StmtKind::Return(call(
                "slice.sub",
                vec![var("s"), int(1), field(var("s"), "len")],
            )))],
        );

        // Helper testing Slice straddling ABI slots 5 & 6 (5 i64s + Slice<u8>)
        let straddle_fn = func(
            "straddle",
            vec![
                param("a", Type::I64),
                param("b", Type::I64),
                param("c", Type::I64),
                param("d", Type::I64),
                param("e", Type::I64),
                param("s", Type::Slice(Box::new(Type::U8))),
            ],
            Type::I64,
            vec![st(StmtKind::Return(bin(
                BinOp::Add,
                bin(BinOp::Add, var("a"), var("e")),
                bin(BinOp::Add, field(var("s"), "len"), index(var("s"), int(0))),
            )))],
        );

        let main_fn = func(
            "main",
            vec![],
            Type::I64,
            vec![
                // Pass string literal directly where Slice<u8> is expected -> returns "bcde" (len=4, [0]='b'=98)
                st(StmtKind::Let {
                    name: "s1".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::U8)),
                    refinement: None,
                    value: call("tail", vec![str_lit("abcde")]),
                }),
                // slice.from_str + slice.sub
                st(StmtKind::Let {
                    name: "s2".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::U8)),
                    refinement: None,
                    value: call(
                        "slice.sub",
                        vec![
                            call("slice.from_str", vec![str_lit("hello")]),
                            int(1),
                            int(4),
                        ],
                    ),
                }),
                // Stack [u8; 8] -> slice.from_array -> slice.store_u8 -> slice.load_u8
                st(StmtKind::Let {
                    name: "arr".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::Array(Box::new(Type::U8), 8),
                    refinement: None,
                    value: ex(ExprKind::ArrayRepeat(Box::new(int(0)), 8)),
                }),
                st(StmtKind::Let {
                    name: "sa".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::U8)),
                    refinement: None,
                    value: call("slice.from_array", vec![var("arr"), int(2), int(4)]),
                }),
                st(StmtKind::Expr(call(
                    "slice.store_u8",
                    vec![var("sa"), int(1), int(33)],
                ))),
                // slice.from_buf using slice.ptr(sa)
                st(StmtKind::Let {
                    name: "sb".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::U8)),
                    refinement: None,
                    value: call(
                        "slice.from_buf",
                        vec![call("slice.ptr", vec![var("sa")]), int(1), int(2)],
                    ),
                }),
                // straddle(1, 2, 3, 4, 5, "A") => 1 + 5 + 1 + 65 = 72
                st(StmtKind::Let {
                    name: "st_res".to_string(),
                    ownership: Ownership::Copy,
                    ty: Type::I64,
                    refinement: None,
                    value: call(
                        "straddle",
                        vec![int(1), int(2), int(3), int(4), int(5), str_lit("A")],
                    ),
                }),
                // Expected:
                // s1.len (4) + (s1[0] - 97 = 1) + slice.len(s2) (3) + (slice.load_u8(s2, 0) - 100 = 1)
                // + slice.load_u8(sb, 0) (33) + st_res (72) = 114
                st(StmtKind::Return(bin(
                    BinOp::Add,
                    bin(
                        BinOp::Add,
                        field(var("s1"), "len"),
                        bin(BinOp::Sub, index(var("s1"), int(0)), int(97)),
                    ),
                    bin(
                        BinOp::Add,
                        bin(
                            BinOp::Add,
                            call("slice.len", vec![var("s2")]),
                            bin(
                                BinOp::Sub,
                                call("slice.load_u8", vec![var("s2"), int(0)]),
                                int(100),
                            ),
                        ),
                        bin(
                            BinOp::Add,
                            call("slice.load_u8", vec![var("sb"), int(0)]),
                            var("st_res"),
                        ),
                    ),
                ))),
            ],
        );

        let prog = empty_prog(vec![sub_fn, straddle_fn, main_fn]);
        assert_eq!(run_linux_x64(&prog).0, 114);
        assert_eq!(run_wasm32(&prog), 114);
    }

    #[test]
    fn test_linux_io_write_slice_const_str_and_mem_free() {
        let mut prog = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![
                st(StmtKind::Expr(call("io.write_str", vec![var("PREFIX")]))),
                st(StmtKind::Let {
                    name: "buf".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::I64,
                    refinement: None,
                    value: call("mem.alloc", vec![int(4096)]),
                }),
                st(StmtKind::Let {
                    name: "s".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::U8)),
                    refinement: None,
                    value: call("slice.from_buf", vec![var("buf"), int(0), int(2)]),
                }),
                st(StmtKind::Expr(call(
                    "slice.store_u8",
                    vec![var("s"), int(0), int(b'O' as i64)],
                ))),
                st(StmtKind::Expr(call(
                    "slice.store_u8",
                    vec![var("s"), int(1), int(b'K' as i64)],
                ))),
                st(StmtKind::Expr(call(
                    "io.write_slice",
                    vec![int(1), var("s")],
                ))),
                st(StmtKind::Expr(call(
                    "mem.free",
                    vec![var("buf"), int(4096)],
                ))),
                st(StmtKind::Return(int(0))),
            ],
        )]);
        prog.consts.push(ConstDecl {
            is_pub: true,
            crate_name: "main".to_string(),
            name: "PREFIX".to_string(),
            ty: Type::Slice(Box::new(Type::U8)),
            value: str_lit("WORD:"),
            span: sp(),
        });

        let (code, stdout) = run_linux_x64(&prog);
        assert_eq!(code, 0);
        assert_eq!(stdout, "WORD:OK");
    }

    #[test]
    fn test_explicit_enum_discriminants_nested_structs_and_defaults() {
        let mut prog = empty_prog(vec![
            func(
                "bump",
                vec![param("o", Type::Struct("Outer".to_string()))],
                Type::I64,
                vec![
                    st(StmtKind::FieldAssign {
                        target: "o".to_string(),
                        fields: vec!["inner".to_string(), "x".to_string()],
                        value: bin(BinOp::Add, field(field(var("o"), "inner"), "x"), int(5)),
                    }),
                    st(StmtKind::Return(field(field(var("o"), "inner"), "x"))),
                ],
            ),
            func(
                "main",
                vec![],
                Type::I64,
                vec![
                    // Construct Outer omitting `tag` (default 7), `buf` (default [2; 4]), `label` (default "hi")
                    st(StmtKind::Let {
                        name: "o".to_string(),
                        ownership: Ownership::Own,
                        ty: Type::Struct("Outer".to_string()),
                        refinement: None,
                        value: ex(ExprKind::StructLit {
                            type_args: Vec::new(),
                            name: "Outer".to_string(),
                            fields: vec![(
                                "inner".to_string(),
                                ex(ExprKind::StructLit {
                                    type_args: Vec::new(),
                                    name: "Inner".to_string(),
                                    fields: vec![], // uses defaults: x=10, tag=7
                                }),
                            )],
                        }),
                    }),
                    // Multi-level nested field assign: o.inner.tag = 9
                    st(StmtKind::FieldAssign {
                        target: "o".to_string(),
                        fields: vec!["inner".to_string(), "tag".to_string()],
                        value: int(9),
                    }),
                    st(StmtKind::Expr(call("bump", vec![var("o")]))),
                    // Match explicit enum discriminant (Status::NotFound = 104, Status::Err = -5)
                    st(StmtKind::Let {
                        name: "e".to_string(),
                        ownership: Ownership::Copy,
                        ty: Type::Enum("Status".to_string()),
                        refinement: None,
                        value: ex(ExprKind::EnumVariant {
                            type_args: Vec::new(),
                            enum_name: "Status".to_string(),
                            variant: "NotFound".to_string(),
                            payload: None,
                        }),
                    }),
                    st(StmtKind::Return(bin(
                        BinOp::Add,
                        bin(
                            BinOp::Add,
                            field(field(var("o"), "inner"), "x"),
                            field(field(var("o"), "inner"), "tag"),
                        ),
                        bin(
                            BinOp::Add,
                            bin(
                                BinOp::Add,
                                field(field(var("o"), "label"), "len"),
                                index(field(var("o"), "buf"), int(3)),
                            ),
                            bin(
                                BinOp::Add,
                                bin(BinOp::Sub, var("e"), int(100)),
                                ex(ExprKind::EnumVariant {
                                    type_args: Vec::new(),
                                    enum_name: "Status".to_string(),
                                    variant: "Err".to_string(),
                                    payload: None,
                                }),
                            ),
                        ),
                    ))),
                ],
            ),
        ]);

        prog.enums.push(EnumDecl {
            type_params: Vec::new(),
            mono_origin: None,
            is_pub: true,
            crate_name: "main".to_string(),
            name: "Status".to_string(),
            variants: vec![
                EnumVariantDecl {
                    name: "Ok".to_string(),
                    discriminant: 200,
                    payload: None,
                },
                EnumVariantDecl {
                    name: "NotFound".to_string(),
                    discriminant: 104,
                    payload: None,
                },
                EnumVariantDecl {
                    name: "Err".to_string(),
                    discriminant: -5,
                    payload: None,
                },
            ],
            span: sp(),
        });

        prog.structs.push(StructDecl {
            view_fields: Vec::new(),
            field_ranges: Vec::new(),
            type_params: Vec::new(),
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            mono_origin: None,
            instance_args: Vec::new(),
            is_pub: true,
            crate_name: "main".to_string(),
            name: "Inner".to_string(),
            fields: vec![("x".to_string(), Type::I64), ("tag".to_string(), Type::U8)],
            defaults: vec![Some(int(10)), Some(int(7))],
            span: sp(),
        });

        prog.structs.push(StructDecl {
            view_fields: Vec::new(),
            field_ranges: Vec::new(),
            type_params: Vec::new(),
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            mono_origin: None,
            instance_args: Vec::new(),
            is_pub: true,
            crate_name: "main".to_string(),
            name: "Outer".to_string(),
            fields: vec![
                ("inner".to_string(), Type::Struct("Inner".to_string())),
                ("buf".to_string(), Type::Array(Box::new(Type::U8), 4)),
                ("label".to_string(), Type::Slice(Box::new(Type::U8))),
            ],
            defaults: vec![
                None,
                Some(ex(ExprKind::ArrayRepeat(Box::new(int(2)), 4))),
                Some(str_lit("hi")),
            ],
            span: sp(),
        });

        assert_eq!(run_linux_x64(&prog).0, 22);
        assert_eq!(run_wasm32(&prog), 22);

        prog.functions[0].params[0].ownership = Ownership::Inout;
        assert_eq!(run_linux_x64(&prog).0, 27);
        assert_eq!(run_wasm32(&prog), 27);
    }

    #[test]
    fn test_baremetal_rejects_linux_only_intrinsics() {
        for (callee, args) in [
            ("io.write_str", vec![str_lit("hi")]),
            ("io.write_slice", vec![int(1), str_lit("hi")]),
            ("io.write", vec![int(1), int(0), int(0)]),
            ("io.println", vec![int(1)]),
            ("mem.alloc", vec![int(4096)]),
            ("mem.free", vec![int(0), int(4096)]),
            ("os.argc", vec![]),
            ("clock.now_ns", vec![]),
        ] {
            let prog = empty_prog(vec![func(
                "main",
                vec![],
                Type::I64,
                vec![
                    st(StmtKind::Expr(call(callee, args))),
                    st(StmtKind::Return(int(0))),
                ],
            )]);
            let res = compile_to_baremetal_bytes(&prog, 0x100000);
            assert!(
                res.is_err(),
                "baremetal-x64 MUST reject Linux-only intrinsic '{}'",
                callee
            );
        }

        // Pure hardware & slice ops MUST succeed on baremetal-x64 with ZERO `syscall` (0f 05)!
        let ok_prog = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![
                st(StmtKind::Let {
                    name: "s".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::U8)),
                    refinement: None,
                    value: call("slice.from_str", vec![str_lit("bare")]),
                }),
                st(StmtKind::Let {
                    name: "t".to_string(),
                    ownership: Ownership::Copy,
                    ty: Type::I64,
                    refinement: None,
                    value: call("hw.rdtsc", vec![]),
                }),
                st(StmtKind::Return(bin(
                    BinOp::Add,
                    field(var("s"), "len"),
                    bin(BinOp::BitAnd, var("t"), int(1)),
                ))),
            ],
        )]);
        let raw = compile_to_baremetal_bytes(&ok_prog, 0x100000).unwrap();
        assert!(
            !raw.windows(2).any(|w| w == [0x0f, 0x05]),
            "baremetal-x64 emitted forbidden syscall (0f 05)"
        );
    }

    #[test]
    fn test_slice_i64_and_nested_slice_returns() {
        let sub_fn = func(
            "drop1",
            vec![param("s", Type::Slice(Box::new(Type::U8)))],
            Type::Slice(Box::new(Type::U8)),
            vec![st(StmtKind::Return(call(
                "slice.sub",
                vec![var("s"), int(1), field(var("s"), "len")],
            )))],
        );

        let sum_slices = func(
            "sum_slices",
            vec![
                param("a", Type::Slice(Box::new(Type::U8))),
                param("b", Type::Slice(Box::new(Type::U8))),
            ],
            Type::I64,
            vec![st(StmtKind::Return(bin(
                BinOp::Add,
                bin(BinOp::Add, field(var("a"), "len"), field(var("b"), "len")),
                bin(
                    BinOp::Sub,
                    bin(BinOp::Add, index(var("a"), int(0)), index(var("b"), int(0))),
                    int(190),
                ),
            )))],
        );

        let main_fn = func(
            "main",
            vec![],
            Type::I64,
            vec![
                // [i64; 6] -> slice.from_array(arr, 1, 4) -> slice.sub(s, 1, 3) (verifies 8-byte stride!)
                st(StmtKind::Let {
                    name: "arr".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::Array(Box::new(Type::I64), 6),
                    refinement: None,
                    value: ex(ExprKind::ArrayLit(vec![
                        int(10),
                        int(20),
                        int(30),
                        int(40),
                        int(50),
                        int(60),
                    ])),
                }),
                st(StmtKind::Let {
                    name: "s".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::I64)),
                    refinement: None,
                    value: call("slice.from_array", vec![var("arr"), int(1), int(4)]),
                }),
                st(StmtKind::Let {
                    name: "sub".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::I64)),
                    refinement: None,
                    value: call("slice.sub", vec![var("s"), int(1), int(3)]),
                }),
                // sub[0] was 30, sub[1] was 40; mutate sub[1] = 45 via slice.store_i64
                st(StmtKind::Expr(call(
                    "slice.store_i64",
                    vec![var("sub"), int(1), int(45)],
                ))),
                // Nested calls returning Slice<u8> passed to another function:
                // drop1("abcd") = "bcd" (len 3, [0]='b'=98), drop1("xyz") = "yz" (len 2, [0]='y'=121)
                // sum_slices = (3 + 2) + (98 + 121 - 190) = 5 + 29 = 34
                st(StmtKind::Let {
                    name: "nested".to_string(),
                    ownership: Ownership::Copy,
                    ty: Type::I64,
                    refinement: None,
                    value: call(
                        "sum_slices",
                        vec![
                            call("drop1", vec![str_lit("abcd")]),
                            call("drop1", vec![str_lit("xyz")]),
                        ],
                    ),
                }),
                // sub[0] (30) + slice.load_i64(sub, 1) (45) + sub.len (2) + nested (34) = 111
                st(StmtKind::Return(bin(
                    BinOp::Add,
                    bin(
                        BinOp::Add,
                        index(var("sub"), int(0)),
                        call("slice.load_i64", vec![var("sub"), int(1)]),
                    ),
                    bin(BinOp::Add, field(var("sub"), "len"), var("nested")),
                ))),
            ],
        );

        let prog = empty_prog(vec![sub_fn, sum_slices, main_fn]);
        assert_eq!(run_linux_x64(&prog).0, 111);
        assert_eq!(run_wasm32(&prog), 111);
    }

    fn parse_word(src: &str) -> Program {
        let tokens = word_parse::lexer::tokenize(src).expect("tokenize");
        let mut parser = word_parse::parser::Parser::new(tokens);
        parser.parse_program().expect("parse")
    }

    #[test]
    fn test_let_match_struct_refined_slice_array_and_early_return_all_backends() {
        let src = r#"
            pub struct Point {
                x: i64,
                y: i64
            }

            pub fn pick_point(k: i64) -> i64 {
                let p: Point = match k {
                    1 => Point { x: 10, y: 20 },
                    2 => {
                        let base: i64 = 5;
                        Point { x: base * 3, y: base * 4 }
                    },
                    _ => {
                        ret 99;
                    }
                };
                let pos: i64{v > 0} = match k {
                    1 => 7,
                    2 => 11,
                    _ => 1
                };
                let s: Slice<u8> = match k {
                    1 => slice.from_str("abc"),
                    _ => slice.from_str("wxyz")
                };
                let arr: [u8; 4] = match k {
                    1 => [1, 2, 3, 4],
                    _ => [5, 6, 7, 8]
                };
                let flag: bool = match k {
                    1 => true,
                    _ => false
                };
                let b: u8 = match k {
                    1 => 250,
                    _ => 4
                };
                let acc: i64 = 0;
                let i: i64 = 0;
                while i < 3 {
                    let step: i64 = match i {
                        2 => {
                            break;
                        },
                        _ => 2
                    };
                    acc = acc + step;
                    i = i + 1;
                }
                let fval: i64 = 0;
                if flag {
                    fval = 1;
                }
                // For k=1: p(10+20=30) + pos(7) + s.len(3) + arr[2](3) + fval(1) + b(250 - 240=10) + acc(4) = 58
                // For k=2: p(15+20=35) + pos(11) + s.len(4) + arr[2](7) + fval(0) + b(4) + acc(4) = 65
                let b_adj: i64 = b;
                if b_adj > 200 {
                    b_adj = b_adj - 240;
                }
                ret p.x + p.y + pos + s.len + arr[2] + fval + b_adj + acc;
            }

            pub fn main() -> i64 {
                // pick_point(1)=58, pick_point(2)=65, pick_point(9)=99 => 58 + 65 - 99 = 24
                ret pick_point(1) + pick_point(2) - pick_point(9);
            }
        "#;
        let prog = parse_word(src);

        // Execute natively on Linux x64 PIE (ZERO SIGSEGV!) and WASM32
        let (exit_code, _) = run_linux_x64(&prog);
        assert_eq!(exit_code, 24, "Linux x64 LetMatch execution mismatch");
        assert_eq!(run_wasm32(&prog), 24, "WASM32 LetMatch execution mismatch");

        // Compile cleanly on PE64, AArch64 ELF64, and Mach-O 64 (macOS & iOS)
        let pe = compile_to_pe64_bytes(&prog).expect("PE64 LetMatch compile failed");
        assert_eq!(&pe[0..2], b"MZ");
        let arm_elf =
            compile_to_elf_arm64_bytes(&prog).expect("AArch64 ELF64 LetMatch compile failed");
        assert_eq!(&arm_elf[0..4], b"\x7fELF");
        let mac = compile_to_macho_arm64_bytes(&prog, crate::macho64::ApplePlatform::MacOS)
            .expect("Mach-O macOS LetMatch compile failed");
        assert_eq!(
            u32::from_le_bytes(mac[0..4].try_into().unwrap()),
            0xFEED_FACF
        );
        let ios = compile_to_macho_arm64_bytes(&prog, crate::macho64::ApplePlatform::IOS)
            .expect("Mach-O iOS LetMatch compile failed");
        assert_eq!(
            u32::from_le_bytes(ios[0..4].try_into().unwrap()),
            0xFEED_FACF
        );
    }

    #[test]
    fn test_x64_and_aarch64_io_print_i64_execution_and_zero_overhead() {
        let src = r#"
            fn main() -> i64 {
                io.print_i64(42);
                ret 0;
            }
        "#;
        let prog = parse_word(src);
        let (code, stdout) = run_linux_x64(&prog);
        assert_eq!(code, 0);
        assert_eq!(
            stdout, "42",
            "io.print_i64 must print '42' without trailing newline"
        );

        let src_neg = r#"
            fn main() -> i64 {
                io.print_i64(-123);
                io.print_i64(0);
                ret 0;
            }
        "#;
        let prog_neg = parse_word(src_neg);
        let (code2, stdout2) = run_linux_x64(&prog_neg);
        assert_eq!(code2, 0);
        assert_eq!(stdout2, "-1230");

        // AArch64 Linux ELF64 also compiles io.print_i64 cleanly
        let arm_bytes =
            compile_to_elf_arm64_bytes(&prog).expect("aarch64 io.print_i64 compile failed");
        assert_eq!(&arm_bytes[0..4], b"\x7fELF");
    }

    #[test]
    fn test_all_six_minimal_binary_size_budgets() {
        let prog = empty_prog(vec![func(
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(int(42)))],
        )]);

        let elf_x64 = compile_to_elf_bytes(&prog).unwrap();
        let elf_arm64 = compile_to_elf_arm64_bytes(&prog).unwrap();
        let wasm = compile_to_wasm_bytes(&prog).unwrap();
        let bare = compile_to_baremetal_bytes(&prog, 0x100000).unwrap();
        let pe = compile_to_pe64_bytes(&prog).unwrap();
        let macho =
            compile_to_macho_arm64_bytes(&prog, crate::macho64::ApplePlatform::MacOS).unwrap();

        assert!(
            elf_x64.len() <= 206,
            "Linux x64 PIE: {} > 206 B",
            elf_x64.len()
        );
        assert!(
            elf_arm64.len() <= 196,
            "ARM64 ELF64: {} > 196 B",
            elf_arm64.len()
        );
        assert!(wasm.len() <= 61, "WASM32: {} > 61 B", wasm.len());
        assert!(bare.len() <= 23, "Bare-Metal x64: {} > 23 B", bare.len());
        assert!(pe.len() <= 1536, "Windows PE32+: {} > 1536 B", pe.len());
        assert!(macho.len() <= 264, "Mach-O 64: {} > 264 B", macho.len());
    }

    #[test]
    fn test_untyped_let_and_let_match_struct_inference_all_backends() {
        let src = r#"
            pub struct HttpRequest {
                method: Slice<u8>,
                path: Slice<u8>,
                status: i64,
                keep_alive: bool,
                version: u8
            }

            pub fn parse_http_request(raw: Slice<u8>, code: i64) -> HttpRequest {
                let m = slice.sub(raw, 0, 3);
                let p = slice.sub(raw, 4, raw.len);
                ret HttpRequest {
                    method: m,
                    path: p,
                    status: code,
                    keep_alive: true,
                    version: 11
                };
            }

            pub fn main() -> i64 {
                let raw = slice.from_str("GET /api/v2");
                // Untyped `let r = parse_http_request(...)` (no `: HttpRequest` annotation!)
                let r = parse_http_request(raw, 200);
                // Untyped `let` from struct field access
                let p = r.path;
                // Untyped `LetMatch` returning a Struct
                let picked = match r.status {
                    200 => parse_http_request(raw, 201),
                    _ => parse_http_request(raw, 500)
                };
                // Explicitly typed equivalent for cross-check
                let r_explicit: HttpRequest = parse_http_request(raw, 200);
                let ka: i64 = 0;
                if r.keep_alive {
                    ka = 1;
                }
                // r.method.len (3) + p.len (7) + (picked.status - 200 = 1) + r.version (11)
                // + ka (1) + r_explicit.path.len (7) + p[0] ('/' = 47) = 77
                ret r.method.len + p.len + (picked.status - 200) + r.version + ka + r_explicit.path.len + p[0];
            }
        "#;
        let prog = parse_word(src);

        assert_eq!(
            run_linux_x64(&prog).0,
            77,
            "Linux x64 untyped let inference mismatch"
        );
        assert_eq!(
            run_wasm32(&prog),
            77,
            "WASM32 untyped let inference mismatch"
        );

        let pe = compile_to_pe64_bytes(&prog).expect("PE64 compile failed");
        assert_eq!(&pe[0..2], b"MZ");
        let arm = compile_to_elf_arm64_bytes(&prog).expect("ARM64 compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
        let mac = compile_to_macho_arm64_bytes(&prog, crate::macho64::ApplePlatform::MacOS)
            .expect("Mach-O compile failed");
        assert_eq!(
            u32::from_le_bytes(mac[0..4].try_into().unwrap()),
            0xFEED_FACF
        );
    }

    #[test]
    fn test_payload_tagged_unions_all_backends_and_c11_header() {
        let src = r#"
            pub struct Pair {
                a: i64,
                b: i64
            }

            pub enum Event {
                Delta(Slice<u8>),
                Err(i64),
                Item(Pair),
                Done
            }

            pub struct Envelope {
                seq: i64,
                ev: Event
            }

            pub fn make_event(k: i64) -> Event {
                if k == 1 {
                    ret Event::Delta("hello");
                }
                if k == 2 {
                    ret Event::Err(42);
                }
                if k == 3 {
                    ret Event::Item(Pair { a: 7, b: 8 });
                }
                ret Event::Done;
            }

            pub fn score_event(e: Event) -> i64 {
                // Deliberately reuse the SAME binding identifier `v` across arms with DIFFERENT types!
                let out = match e {
                    Event::Delta(v) => v.len + v[0],
                    Event::Err(v) => v,
                    Event::Item(v) => v.a + v.b,
                    Event::Done => 3
                };
                ret out;
            }

            pub fn main() -> i64 {
                // 1. Untyped `let` receiving sret payload enum
                let e1 = make_event(1);
                let e2 = make_event(2);
                let e3 = make_event(3);
                let e4 = make_event(4);

                // 2. Payload enum inside a Struct + direct match statement
                let env = Envelope { seq: 10, ev: Event::Delta("ab") };
                let bonus: i64 = 0;
                match env.ev {
                    Event::Delta(s) => {
                        bonus = s.len;
                    },
                    _ => {
                        bonus = 99;
                    }
                };

                // 3. Direct rvalue payload enum passed as function arg
                let rval = score_event(Event::Err(5));

                // score(e1) = 5 + 'h'(104) = 109
                // score(e2) = 42
                // score(e3) = 7 + 8 = 15
                // score(e4) = 3
                // bonus = 2, rval = 5, env.seq = 10
                // total = 109 + 42 + 15 + 3 + 2 + 5 + 10 = 186
                ret score_event(e1) + score_event(e2) + score_event(e3) + score_event(e4) + bonus + rval + env.seq;
            }
        "#;
        let prog = parse_word(src);

        assert_eq!(
            run_linux_x64(&prog).0,
            186,
            "Linux x64 payload union execution mismatch"
        );
        assert_eq!(
            run_wasm32(&prog),
            186,
            "WASM32 payload union execution mismatch"
        );

        let pe = compile_to_pe64_bytes(&prog).expect("PE64 payload union compile failed");
        assert_eq!(&pe[0..2], b"MZ");
        let arm = compile_to_elf_arm64_bytes(&prog).expect("ARM64 payload union compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
        let mac = compile_to_macho_arm64_bytes(&prog, crate::macho64::ApplePlatform::MacOS)
            .expect("Mach-O payload union compile failed");
        assert_eq!(
            u32::from_le_bytes(mac[0..4].try_into().unwrap()),
            0xFEED_FACF
        );

        // Verify C11 tagged union header with `cc -std=c11 -Wall -Wextra -Werror -fsyntax-only`
        let hdr = crate::c_header::generate_c_header(&prog, "event_union_h");
        assert!(hdr.contains("typedef struct Event {"));
        assert!(hdr.contains("int64_t tag;"));
        assert!(hdr.contains("union {"));
        assert!(hdr.contains("word_slice_t Delta;"));
        assert!(hdr.contains("int64_t Err;"));
        assert!(hdr.contains("Pair Item;"));
        assert!(hdr.contains("} payload;"));

        let hdr_path = temp_path("_event_union.h");
        let c_path = temp_path("_event_union_check.c");
        fs::write(&hdr_path, &hdr).expect("write header");
        fs::write(
            &c_path,
            format!(
                "#include \"{}\"\n_Static_assert(sizeof(Event) == 24, \"Event size\");\n_Static_assert(offsetof(Event, payload) == 8, \"Event payload offset\");\nvoid check_c11_event(void) {{ Event e; e.tag = Event_Done; (void)e; }}\n",
                hdr_path
            ),
        )
        .expect("write c check");
        let cc_out = Command::new("cc")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-fsyntax-only",
                &c_path,
            ])
            .output()
            .expect("invoke cc");
        let _ = fs::remove_file(&hdr_path);
        let _ = fs::remove_file(&c_path);
        assert!(
            cc_out.status.success(),
            "C11 header syntax check failed:\n{}\nHeader:\n{}",
            String::from_utf8_lossy(&cc_out.stderr),
            hdr
        );
    }

    #[test]
    fn test_posix_fs_open_write_read_close_live_x64_and_arm64() {
        let tmp_file = temp_path("_posix_fs.txt");
        let src = format!(
            r#"
            fn main() -> i64 {{
                // O_WRONLY(1) | O_CREAT(64) | O_TRUNC(512) = 577, mode 0644 = 420
                let w_ok: i64 = match fs.open("{path}", 577, 420) {{
                    FileResult::Ok(wfd) => {{
                        let nw = fs.write(wfd, "HELLO_WORD");
                        let c1 = fs.close(wfd);
                        if nw != 10 || c1 != 0 {{ 2 }} else {{ 0 }}
                    }},
                    FileResult::Err(_) => 1
                }};
                if w_ok != 0 {{ ret w_ok; }}

                let buf: [u8; 32] = [0; 32];
                let out = slice.from_array(buf, 0, 32);
                // O_RDONLY = 0
                let r_ok: i64 = match fs.open("{path}", 0, 0) {{
                    FileResult::Ok(rfd) => {{
                        let nr = fs.read(rfd, out);
                        let c2 = fs.close(rfd);
                        if nr != 10 || c2 != 0 {{ 4 }} else {{ 0 }}
                    }},
                    FileResult::Err(_) => 3
                }};
                if r_ok != 0 {{ ret r_ok; }}

                // Verify exact content: 'H'=72, 'E'=69, '_'=95, 'W'=87, 'D'=68
                if buf[0] != 72 || buf[1] != 69 || buf[5] != 95 || buf[6] != 87 || buf[9] != 68 {{
                    ret 5;
                }}
                ret 42;
            }}
        "#,
            path = tmp_file
        );
        let prog = parse_word(&src);

        let x64_bytes = compile_to_elf_bytes(&prog).expect("x64 POSIX fs compile failed");
        assert_eq!(&x64_bytes[0..4], b"\x7fELF");
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let (code, _) = run_linux_x64(&prog);
            let _ = fs::remove_file(&tmp_file);
            assert_eq!(code, 42, "POSIX fs.open/write/read/close round-trip failed");
        }

        let arm = compile_to_elf_arm64_bytes(&prog).expect("ARM64 POSIX fs compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
    }

    #[test]
    fn test_posix_os_exec_sh_live_x64_and_arm64() {
        let src = r#"
            fn main() -> i64 {
                let r1 = os.exec_sh("exit 7");
                let r2 = os.exec_sh("true");
                if r2 != 0 { ret 99; }
                ret r1;
            }
        "#;
        let prog = parse_word(src);

        let x64_bytes = compile_to_elf_bytes(&prog).expect("x64 os.exec_sh compile failed");
        assert_eq!(&x64_bytes[0..4], b"\x7fELF");
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let (code, _) = run_linux_x64(&prog);
            assert_eq!(code, 7, "os.exec_sh('exit 7') must return 7");
        }

        let arm = compile_to_elf_arm64_bytes(&prog).expect("ARM64 os.exec_sh compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
    }

    #[test]
    fn test_posix_net_tcp_loopback_live_x64_and_arm64() {
        // Reserve a free ephemeral port on 127.0.0.1 and release it before WORD binds it
        let port = {
            let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind ephemeral port");
            listener.local_addr().unwrap().port()
        };

        let src = format!(
            r#"
            fn main() -> i64 {{
                let buf: [u8; 16] = [0; 16];
                let rslice = slice.from_array(buf, 0, 16);
                let rc: i64 = match net.tcp_listen({port}) {{
                    TcpListenerResult::Ok(lfd) => {{
                        let r1: i64 = match net.tcp_connect(2130706433, {port}) {{
                            TcpStreamResult::Ok(cfd) => {{
                                let r2: i64 = match net.tcp_accept(lfd) {{
                                    TcpStreamResult::Ok(sfd) => {{
                                        let sent = net.send(cfd, "PING");
                                        let recvd = net.recv(sfd, rslice);
                                        let _ = net.close(sfd);
                                        if sent != 4 || recvd != 4 {{ 4 }} else {{ 0 }}
                                    }},
                                    TcpStreamResult::Err(_) => 3
                                }};
                                let _ = net.close(cfd);
                                r2
                            }},
                            TcpStreamResult::Err(_) => 2
                        }};
                        let _ = net.close(lfd);
                        r1
                    }},
                    TcpListenerResult::Err(_) => 1
                }};
                if rc != 0 {{ ret rc; }}
                // 'P'=80, 'I'=73, 'N'=78, 'G'=71
                if buf[0] != 80 || buf[1] != 73 || buf[2] != 78 || buf[3] != 71 {{ ret 5; }}
                ret 55;
            }}
        "#,
            port = port
        );
        let prog = parse_word(&src);

        let x64_bytes = compile_to_elf_bytes(&prog).expect("x64 POSIX TCP compile failed");
        assert_eq!(&x64_bytes[0..4], b"\x7fELF");
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let (code, _) = run_linux_x64(&prog);
            assert_eq!(
                code, 55,
                "POSIX loopback TCP listen/connect/accept/send/recv/close failed"
            );
        }

        let arm = compile_to_elf_arm64_bytes(&prog).expect("ARM64 POSIX TCP compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
    }

    #[test]
    fn test_posix_syscalls_fail_closed_on_unsupported_targets() {
        let cases: &[(&str, Vec<Expr>)] = &[
            ("fs.open", vec![str_lit("/tmp/a"), int(0), int(0)]),
            ("fs.read", vec![int(0), str_lit("ab")]),
            ("fs.write", vec![int(1), str_lit("ab")]),
            ("fs.close", vec![int(3)]),
            ("net.tcp_listen", vec![int(8080)]),
            ("net.tcp_accept", vec![int(3)]),
            ("net.tcp_connect", vec![int(2130706433), int(8080)]),
            ("net.send", vec![int(3), str_lit("hi")]),
            ("net.recv", vec![int(3), str_lit("hi")]),
            ("net.close", vec![int(3)]),
            ("os.exec_sh", vec![str_lit("true")]),
        ];

        for (callee, args) in cases {
            let prog = empty_prog(vec![func(
                "main",
                vec![],
                Type::I64,
                vec![
                    st(StmtKind::Expr(call(callee, args.clone()))),
                    st(StmtKind::Return(int(0))),
                ],
            )]);
            let exec = *callee == "os.exec_sh";
            assert!(
                compile_to_baremetal_bytes(&prog, 0x100000).is_err(),
                "baremetal-x64 must reject '{}'",
                callee
            );
            assert!(
                compile_to_wasm_bytes(&prog).is_err(),
                "wasm32 must reject '{}'",
                callee
            );
            assert_eq!(
                compile_to_pe64_bytes(&prog).is_err(),
                exec,
                "pe64 '{}'",
                callee
            );
            assert!(
                compile_to_macho_arm64_bytes(&prog, crate::macho64::ApplePlatform::MacOS).is_ok(),
                "macho64-macos must accept '{}'",
                callee
            );
            assert_eq!(
                compile_to_macho_arm64_bytes(&prog, crate::macho64::ApplePlatform::IOS).is_err(),
                exec,
                "macho64-ios '{}'",
                callee
            );
        }
    }

    #[test]
    fn test_c_header_sret_pub_const_enum_and_empty_struct_c11() {
        let src = r#"
            enum Color { Red = 1, Blue = 2 }
            pub const DEFAULT_COLOR: Color = Color::Blue;
            pub struct Empty {}
            pub struct Pt { x: i64, y: i64 }
            pub enum Msg { Ok(Pt), None }

            pub fn make_pt(x: i64, y: i64) -> Pt {
                ret Pt { x: x, y: y };
            }
            pub fn make_msg() -> Msg {
                ret Msg::Ok(Pt { x: 3, y: 4 });
            }
            pub fn make_empty() -> Empty {
                ret Empty {};
            }
            fn main() -> i64 {
                ret 0;
            }
        "#;
        let prog = parse_word(src);
        let layouts = TypeLayouts::build(&prog).expect("TypeLayouts::build");
        let empty_layout = layouts.structs.get("Empty").expect("Empty layout");
        assert_eq!(
            empty_layout.size, 1,
            "Empty struct must have size 1 to match C11"
        );
        assert_eq!(empty_layout.align, 1, "Empty struct must have align 1");

        let hdr = crate::c_header::generate_c_header(&prog, "bugfix_abi_h");
        assert!(
            hdr.contains("Pt* make_pt(Pt* _out, int64_t x, int64_t y);"),
            "Expected sret _out param for make_pt:\n{}",
            hdr
        );
        assert!(
            hdr.contains("Msg* make_msg(Msg* _out);"),
            "Expected sret _out param for make_msg:\n{}",
            hdr
        );
        assert!(
            hdr.contains("Empty* make_empty(Empty* _out);"),
            "Expected sret _out param for make_empty:\n{}",
            hdr
        );
        let color_pos = hdr.find("typedef int64_t Color;").expect("Color typedef");
        let const_pos = hdr
            .find("static const Color DEFAULT_COLOR = INT64_C(2);")
            .expect("DEFAULT_COLOR const");
        assert!(
            color_pos < const_pos,
            "Scalar enum typedef must precede pub const using it:\n{}",
            hdr
        );

        let hdr_path = temp_path("_bugfix_abi.h");
        let c_path = temp_path("_bugfix_abi_check.c");
        fs::write(&hdr_path, &hdr).expect("write header");
        fs::write(
            &c_path,
            format!(
                "#include \"{}\"\n_Static_assert(sizeof(Empty) == 1, \"Empty size\");\nvoid check_abi(void) {{ Color c = DEFAULT_COLOR; Pt out_pt; make_pt(&out_pt, 1, 2); Msg out_msg; make_msg(&out_msg); Empty out_e; make_empty(&out_e); (void)c; }}\n",
                hdr_path
            ),
        )
        .expect("write c check");
        let cc_out = Command::new("cc")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-fsyntax-only",
                &c_path,
            ])
            .output()
            .expect("invoke cc");
        let _ = fs::remove_file(&hdr_path);
        let _ = fs::remove_file(&c_path);
        assert!(
            cc_out.status.success(),
            "C11 header syntax check failed:\n{}\nHeader:\n{}",
            String::from_utf8_lossy(&cc_out.stderr),
            hdr
        );
    }

    #[test]
    fn test_let_match_shadowing_and_nested_let_match_all_backends() {
        let src = r#"
            enum Val { Num(i64), Empty }
            struct Boxed { v: i64 }

            fn main() -> i64 {
                let e = Val::Num(10);
                let e = match e {
                    Val::Num(n) => Val::Num(n + 20),
                    Val::Empty => Val::Empty,
                };
                let e = match e {
                    Val::Num(n) => {
                        let b = match n {
                            30 => Boxed { v: 42 },
                            _ => Boxed { v: 0 },
                        };
                        b
                    },
                    Val::Empty => Boxed { v: 1 },
                };
                ret e.v;
            }
        "#;
        let prog = parse_word(src);

        let (x64_code, _) = run_linux_x64(&prog);
        assert_eq!(x64_code, 42, "x64 LetMatch shadowing failed");

        let wasm_res = run_wasm32(&prog);
        assert_eq!(wasm_res, 42, "wasm32 LetMatch shadowing failed");

        let arm =
            compile_to_elf_arm64_bytes(&prog).expect("aarch64 LetMatch shadowing compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");

        let pe = compile_to_pe64_bytes(&prog).expect("pe64 LetMatch shadowing compile failed");
        assert_eq!(&pe[0..2], b"MZ");
    }

    #[test]
    fn test_aggregate_self_assignment_aliasing_live_x64_and_wasm() {
        let src = r#"
            struct Pt { x: i64, y: i64 }
            struct Wrap { pt: Pt }
            enum Ev { Pair(Pt), Done }

            fn swap(view p: Pt) -> Pt {
                ret Pt { x: p.y, y: p.x };
            }

            fn flip_ev(view e: Ev) -> Ev {
                match e {
                    Ev::Pair(p) => { ret Ev::Pair(Pt { x: p.y, y: p.x }); },
                    Ev::Done => { ret Ev::Done; },
                }
                ret Ev::Done;
            }

            fn main() -> i64 {
                let p = Pt { x: 3, y: 7 };
                p = swap(p);
                // Now p = (7, 3)
                if p.x != 7 || p.y != 3 { ret 1; }

                p = Pt { x: p.y, y: p.x };
                // Now p = (3, 7)
                if p.x != 3 || p.y != 7 { ret 2; }

                let w = Wrap { pt: Pt { x: 11, y: 29 } };
                w.pt = swap(w.pt);
                if w.pt.x != 29 || w.pt.y != 11 { ret 3; }
                w.pt = Pt { x: w.pt.y, y: w.pt.x };
                if w.pt.x != 11 || w.pt.y != 29 { ret 4; }

                let ev = Ev::Pair(Pt { x: 5, y: 9 });
                ev = flip_ev(ev);
                let out = match ev {
                    Ev::Pair(q) => q.x * 10 + q.y,
                    Ev::Done => 0,
                };
                // q = (9, 5) -> 95
                ret out;
            }
        "#;
        let prog = parse_word(src);

        let (x64_code, _) = run_linux_x64(&prog);
        assert_eq!(
            x64_code, 95,
            "x64 aggregate self-assignment aliasing failed"
        );

        let wasm_res = run_wasm32(&prog);
        assert_eq!(
            wasm_res, 95,
            "wasm32 aggregate self-assignment aliasing failed"
        );

        let arm = compile_to_elf_arm64_bytes(&prog)
            .expect("aarch64 aggregate self-assignment compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");

        let pe =
            compile_to_pe64_bytes(&prog).expect("pe64 aggregate self-assignment compile failed");
        assert_eq!(&pe[0..2], b"MZ");
    }

    #[test]
    fn test_posix_os_exec_sh_signal_137_and_len_fail_closed() {
        let long_4096 = "a".repeat(4096);
        let src = format!(
            r#"
            fn main() -> i64 {{
                let sig_rc = os.exec_sh("kill -9 $$");
                if sig_rc != 137 {{ ret 1; }}
                let open_err: i64 = match fs.open("{long}", 0, 0) {{
                    FileResult::Ok(f) => {{ let _ = fs.close(f); 0 }},
                    FileResult::Err(e) => e
                }};
                if open_err != -36 {{ ret 2; }}
                let too_long_exec = os.exec_sh("{long}");
                if too_long_exec != -7 {{ ret 3; }}
                ret 137;
            }}
        "#,
            long = long_4096
        );
        let prog = parse_word(&src);

        let x64_bytes =
            compile_to_elf_bytes(&prog).expect("x64 os.exec_sh signal/len compile failed");
        assert_eq!(&x64_bytes[0..4], b"\x7fELF");
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let (x64_code, _) = run_linux_x64(&prog);
            assert_eq!(
                x64_code, 137,
                "os.exec_sh signal 137 or >4095B fail-closed check failed"
            );
        }

        let arm = compile_to_elf_arm64_bytes(&prog)
            .expect("aarch64 os.exec_sh signal/len compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
    }

    #[test]
    fn test_x64_untyped_str_leaf_fn_no_oob() {
        let src = r#"
            const GREET: Slice<u8> = "hello";

            fn str_len_helper() -> i64 {
                let s = "hi";
                ret s.len;
            }

            fn const_str_helper() -> i64 {
                let s = GREET;
                ret s.len;
            }

            fn main() -> i64 {
                ret str_len_helper() + const_str_helper();
            }
        "#;
        let prog = parse_word(src);

        let (x64_code, _) = run_linux_x64(&prog);
        assert_eq!(x64_code, 7, "x64 untyped str leaf fn failed");

        let wasm_res = run_wasm32(&prog);
        assert_eq!(wasm_res, 7, "wasm32 untyped str leaf fn failed");

        let arm =
            compile_to_elf_arm64_bytes(&prog).expect("aarch64 untyped str leaf fn compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");

        let pe = compile_to_pe64_bytes(&prog).expect("pe64 untyped str leaf fn compile failed");
        assert_eq!(&pe[0..2], b"MZ");
    }

    #[test]
    fn test_shadow_aggregate_with_scalar_let_match_regression() {
        // Permanent regression test from differential fuzzer (`/tmp/fuzz_repro.word`):
        // `let e: i64 = match e { ... }` shadows aggregate payload enum `e` with scalar `i64`.
        let src = r#"
            enum Msg {
                Num(i64) = 90,
                Bytes(Slice<u8>) = 118,
                Empty = 161
            }

            fn mk(k: i64) -> Msg {
                if k == 0 { ret Msg::Num(-95); }
                if k == 1 { ret Msg::Bytes(slice.from_str("e10X02c3")); }
                ret Msg::Empty;
            }

            fn main() -> i64 {
                let e = mk(1);
                let e: i64 = match e {
                    Msg::Num(v) => wrapping_add(v, 11),
                    Msg::Bytes(s) => s.len + 7,
                    Msg::Empty => 29
                };
                ret e;
            }
        "#;
        let prog = parse_word(src);

        let (x64_code, _) = run_linux_x64(&prog);
        assert_eq!(
            x64_code, 15,
            "Linux x64 shadow aggregate-to-scalar LetMatch mismatch"
        );

        let wasm_res = run_wasm32(&prog);
        assert_eq!(
            wasm_res, 15,
            "WASM32 shadow aggregate-to-scalar LetMatch mismatch"
        );

        let pe = compile_to_pe64_bytes(&prog)
            .expect("PE64 shadow aggregate-to-scalar LetMatch compile failed");
        assert_eq!(&pe[0..2], b"MZ");

        let arm = compile_to_elf_arm64_bytes(&prog)
            .expect("AArch64 shadow aggregate-to-scalar LetMatch compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
    }
}
