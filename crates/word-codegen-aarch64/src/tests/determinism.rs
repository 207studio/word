#[test]
fn test_complex_program_determinism_elf_macho_and_c_header() {
    let prog = Program {
        drops: Vec::new(),
        extern_fns: Vec::new(),
        dispatch_tables: Default::default(),
        imports: vec![],
        uses: vec![],
        consts: vec![
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "MAGIC".to_string(),
                ty: Type::I64,
                value: bin(BinOp::Add, int(40), int(2)),
                span: sp(),
            },
            ConstDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "TAG_BYTE".to_string(),
                ty: Type::U8,
                value: int(0x7F),
                span: sp(),
            },
        ],
        resources: vec![],
        structs: vec![
            StructDecl {
                view_fields: Vec::new(),
                field_ranges: Vec::new(),
                is_opaque: false,
                models: Vec::new(),
                invariants: Vec::new(),
                type_params: Vec::new(),
                mono_origin: None,
                instance_args: Vec::new(),
                is_pub: true,
                crate_name: "main".to_string(),
                name: "Inner".to_string(),
                fields: vec![
                    ("flag".to_string(), Type::U8),
                    ("val".to_string(), Type::I64),
                ],
                defaults: vec![Some(int(7)), Some(var("MAGIC"))],
                span: sp(),
            },
            StructDecl {
                view_fields: Vec::new(),
                field_ranges: Vec::new(),
                is_opaque: false,
                models: Vec::new(),
                invariants: Vec::new(),
                type_params: Vec::new(),
                mono_origin: None,
                instance_args: Vec::new(),
                is_pub: true,
                crate_name: "main".to_string(),
                name: "Outer".to_string(),
                fields: vec![
                    ("inner".to_string(), Type::Struct("Inner".to_string())),
                    ("buf".to_string(), Type::Array(Box::new(Type::U8), 8)),
                    ("view".to_string(), Type::Slice(Box::new(Type::U8))),
                ],
                defaults: vec![None, None, None],
                span: sp(),
            },
        ],
        enums: vec![EnumDecl {
            type_params: Vec::new(),
            mono_origin: None,
            is_pub: true,
            crate_name: "main".to_string(),
            name: "Status".to_string(),
            variants: vec![
                EnumVariantDecl {
                    name: "Ok".to_string(),
                    discriminant: 100,
                    payload: None,
                },
                EnumVariantDecl {
                    name: "Err".to_string(),
                    discriminant: 404,
                    payload: None,
                },
            ],
            span: sp(),
        }],
        type_aliases: vec![],
        ifaces: vec![],
        iface_impls: vec![],
        functions: vec![
            func(
                true,
                "fact",
                vec![param("n", Type::I64)],
                Type::I64,
                vec![
                    st(StmtKind::If {
                        cond: bin(BinOp::Le, var("n"), int(1)),
                        then_body: vec![st(StmtKind::Return(int(1)))],
                        else_body: vec![],
                    }),
                    st(StmtKind::Return(bin(
                        BinOp::Mul,
                        var("n"),
                        call("fact", vec![bin(BinOp::Sub, var("n"), int(1))]),
                    ))),
                ],
            ),
            func(
                true,
                "process",
                vec![
                    param("s", Type::Slice(Box::new(Type::U8))),
                    param("code", Type::Enum("Status".to_string())),
                ],
                Type::I64,
                vec![
                    st(StmtKind::Let {
                        name: "o".to_string(),
                        ownership: Ownership::Own,
                        ty: Type::Struct("Outer".to_string()),
                        refinement: None,
                        value: ex(ExprKind::StructLit {
                            type_args: Vec::new(),
                            name: "Outer".to_string(),
                            fields: vec![
                                (
                                    "inner".to_string(),
                                    ex(ExprKind::StructLit {
                                        type_args: Vec::new(),
                                        name: "Inner".to_string(),
                                        fields: vec![],
                                    }),
                                ),
                                (
                                    "buf".to_string(),
                                    ex(ExprKind::ArrayRepeat(Box::new(int(3)), 8)),
                                ),
                                (
                                    "view".to_string(),
                                    call("slice.from_str", vec![str_lit("WORD")]),
                                ),
                            ],
                        }),
                    }),
                    st(StmtKind::FieldAssign {
                        target: "o".to_string(),
                        fields: vec!["inner".to_string(), "flag".to_string()],
                        value: var("TAG_BYTE"),
                    }),
                    st(StmtKind::Let {
                        name: "acc".to_string(),
                        ownership: Ownership::Own,
                        ty: Type::I64,
                        refinement: None,
                        value: int(0),
                    }),
                    st(StmtKind::Let {
                        name: "i".to_string(),
                        ownership: Ownership::Own,
                        ty: Type::I64,
                        refinement: None,
                        value: int(0),
                    }),
                    st(StmtKind::While {
                        test_prefix: Vec::new(),
                        cond: bin(BinOp::Lt, var("i"), call("slice.len", vec![var("s")])),
                        invariants: vec![],
                        decreases: None,
                        body: vec![
                            st(StmtKind::If {
                                cond: bin(BinOp::Ge, var("i"), int(4)),
                                then_body: vec![st(StmtKind::Break)],
                                else_body: vec![],
                            }),
                            st(StmtKind::Assign {
                                name: "acc".to_string(),
                                value: bin(
                                    BinOp::Add,
                                    var("acc"),
                                    call("slice.load_u8", vec![var("s"), var("i")]),
                                ),
                            }),
                            st(StmtKind::Assign {
                                name: "i".to_string(),
                                value: bin(BinOp::Add, var("i"), int(1)),
                            }),
                        ],
                    }),
                    st(StmtKind::Match {
                        scrutinee: var("code"),
                        arms: vec![
                            MatchArm {
                                origin: Default::default(),
                                inout: false,
                                pattern: Some(ex(ExprKind::EnumVariant {
                                    type_args: Vec::new(),
                                    enum_name: "Status".to_string(),
                                    variant: "Ok".to_string(),
                                    payload: None,
                                })),
                                binding: None,
                                body: vec![st(StmtKind::Assign {
                                    name: "acc".to_string(),
                                    value: bin(
                                        BinOp::Add,
                                        var("acc"),
                                        field(field(var("o"), "inner"), "val"),
                                    ),
                                })],
                            },
                            MatchArm {
                                origin: Default::default(),
                                inout: false,
                                pattern: None,
                                binding: None,
                                body: vec![st(StmtKind::Return(int(-1)))],
                            },
                        ],
                    }),
                    st(StmtKind::Return(bin(
                        BinOp::Add,
                        var("acc"),
                        index(field(var("o"), "buf"), int(0)),
                    ))),
                ],
            ),
            func(
                false,
                "dead_unused_helper",
                vec![],
                Type::I64,
                vec![st(StmtKind::Return(int(999)))],
            ),
            func(
                true,
                "main",
                vec![],
                Type::I64,
                vec![
                    st(StmtKind::Let {
                        name: "sl".to_string(),
                        ownership: Ownership::Own,
                        ty: Type::Slice(Box::new(Type::U8)),
                        refinement: None,
                        value: call("slice.from_str", vec![str_lit("HELLO")]),
                    }),
                    st(StmtKind::Return(bin(
                        BinOp::Add,
                        call("fact", vec![int(5)]),
                        call(
                            "process",
                            vec![
                                var("sl"),
                                ex(ExprKind::EnumVariant {
                                    type_args: Vec::new(),
                                    enum_name: "Status".to_string(),
                                    variant: "Ok".to_string(),
                                    payload: None,
                                }),
                            ],
                        ),
                    ))),
                ],
            ),
        ],
    };

    let elf1 = compile_to_elf_arm64_bytes(&prog).expect("elf arm64 run 1");
    let elf2 = compile_to_elf_arm64_bytes(&prog).expect("elf arm64 run 2");
    assert_eq!(
        sha256(&elf1),
        sha256(&elf2),
        "ELF64-ARM64 not bit-deterministic"
    );

    let mac1 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS).expect("macos run 1");
    let mac2 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS).expect("macos run 2");
    assert_eq!(
        sha256(&mac1),
        sha256(&mac2),
        "macOS Mach-O not bit-deterministic"
    );

    let ios1 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::IOS).expect("ios run 1");
    let ios2 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::IOS).expect("ios run 2");
    assert_eq!(
        sha256(&ios1),
        sha256(&ios2),
        "iOS Mach-O not bit-deterministic"
    );
    assert_ne!(mac1, ios1, "macOS and iOS LC_BUILD_VERSION must differ");

    let art = compile_to_object_artifact(&prog).expect("artifact");
    assert!(!art.rodata.is_empty());
    assert!(!art.rodata_relocs.is_empty());
    assert!(art.exports.contains_key("fact"));
    assert!(art.exports.contains_key("process"));
    assert!(art.exports.contains_key("main"));
    assert!(!art.exports.contains_key("dead_unused_helper"));

    let path = temp_path("_complex_macos.o");
    compile_to_macho_arm64(&prog, ApplePlatform::MacOS, &path).expect("write complex macho");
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
            "Unexpected /usr/bin/file output: {}",
            file_stdout
        );
    }
    let _ = fs::remove_file(&path);

    let hdr = generate_c_header(&prog, "my_word_lib_h");
    assert!(hdr.contains("#ifndef MY_WORD_LIB_H"));
    assert!(hdr.contains("#include <stdint.h>"));
    assert!(hdr.contains("#include <stdbool.h>"));
    assert!(
        hdr.contains("typedef struct {\n    const void* ptr;\n    int64_t len;\n} word_slice_t;")
    );
    assert!(hdr.contains("static const int64_t MAGIC = INT64_C(42);"));
    assert!(hdr.contains("static const uint8_t TAG_BYTE = 127U;"));
    assert!(hdr.contains("typedef int64_t Status;"));
    assert!(hdr.contains("static const Status Status_Ok = INT64_C(100);"));
    assert!(hdr.contains("typedef struct Inner {"));
    assert!(hdr.contains("typedef struct Outer {"));
    assert!(hdr.contains("int64_t fact(int64_t n);"));
    assert!(hdr.contains("int64_t process(word_slice_t s, Status code);"));
    assert!(hdr.contains("int64_t main(void);"));
    assert!(!hdr.contains("dead_unused_helper"));

    if std::path::Path::new("/usr/bin/cc").exists() {
        let hdr_path = temp_path("_abi.h");
        let c_src_path = temp_path("_abi_check.c");
        fs::write(&hdr_path, &hdr).expect("write generated C header");
        fs::write(
            &c_src_path,
            format!("#include \"{}\"\nint _word_abi_check_ok = 1;\n", hdr_path),
        )
        .expect("write C syntax probe");
        let cc_out = Command::new("/usr/bin/cc")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-fsyntax-only",
                &c_src_path,
            ])
            .output()
            .expect("run /usr/bin/cc");
        let _ = fs::remove_file(&hdr_path);
        let _ = fs::remove_file(&c_src_path);
        assert!(
            cc_out.status.success(),
            "Generated C11 header failed strict cc -std=c11 check:\n{}\n{}",
            String::from_utf8_lossy(&cc_out.stdout),
            String::from_utf8_lossy(&cc_out.stderr)
        );
    }
}
