use super::*;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;
use std::sync::atomic::Ordering;
use std::{fs, io};

use word_ast::ast::*;

use crate::cache::TMP_SEQ;

fn sp() -> Span {
    Span::new(1, 1)
}

fn int_expr(n: i64) -> Expr {
    Expr {
        kind: ExprKind::Int(n),
        span: sp(),
    }
}

fn var_expr(name: &str) -> Expr {
    Expr {
        kind: ExprKind::Var(name.to_string()),
        span: sp(),
    }
}

fn binop_expr(op: BinOp, l: Expr, r: Expr) -> Expr {
    Expr {
        kind: ExprKind::BinOp(op, Box::new(l), Box::new(r)),
        span: sp(),
    }
}

fn empty_program() -> Program {
    Program {
        imports: Vec::new(),
        uses: Vec::new(),
        consts: Vec::new(),
        resources: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        type_aliases: Vec::new(),
        ifaces: Vec::new(),
        iface_impls: Vec::new(),
        functions: Vec::new(),
        drops: Vec::new(),
        extern_fns: Vec::new(),
        dispatch_tables: Default::default(),
    }
}

fn sample_fn(crate_name: &str, is_pub: bool, name: &str, body: Vec<Stmt>) -> FnDecl {
    FnDecl {
        is_lemma: false,
        is_ghost: false,
        ret_ownership: Ownership::Copy,
        is_pub,
        crate_name: crate_name.to_string(),
        name: name.to_string(),
        params: vec![Param {
            name: "x".to_string(),
            ownership: Ownership::Copy,
            ty: Type::I64,
            refinement: Some(binop_expr(BinOp::Ge, var_expr("v"), int_expr(0))),
            span: sp(),
        }],
        ret_ty: Type::I64,
        ret_refinement: None,
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: vec![binop_expr(BinOp::Ge, var_expr("ret"), int_expr(0))],
        decreases: None,
        body,
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_extern_c: false,
        span: sp(),
    }
}

fn unique_temp_dir(label: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "word_hash_test_{}_{}_{}",
        label,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn shared_hir_preserves_proof_digests_and_reuses_the_summary_store() {
    let mut program = empty_program();
    program.functions.push(sample_fn("app", true, "f", vec![]));
    let hir = word_hir::build_hir(&program);
    let shared = ProgramIndex::with_hir(&program, &hir);
    let standalone = ProgramIndex::new(&program);
    assert!(std::sync::Arc::ptr_eq(&shared.summaries, &hir.summaries));
    let f = &program.functions[0];
    assert_eq!(shared.proof_unit_hash(f), standalone.proof_unit_hash(f));
}

#[test]
fn reexported_sha256_nist_vectors() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let mut h = Sha256::new();
    h.update(b"abc");
    assert_eq!(h.finalize(), sha256_bytes(b"abc"));
}

#[test]
fn contract_hash_is_sha256_alpha_invariant_and_body_independent() {
    let f1 = sample_fn(
        "core",
        true,
        "inc",
        vec![Stmt {
            kind: StmtKind::Return(binop_expr(BinOp::Add, var_expr("x"), int_expr(1))),
            span: sp(),
        }],
    );
    let mut f2 = sample_fn(
        "core",
        true,
        "inc",
        vec![Stmt {
            kind: StmtKind::Return(binop_expr(BinOp::Add, var_expr("n"), int_expr(999))),
            span: sp(),
        }],
    );
    f2.params[0].name = "n".to_string();

    let h1 = contract_hash(&f1);
    let h2 = contract_hash(&f2);
    assert_eq!(h1.len(), 64);
    assert_eq!(h1, h2, "body/param rename must not alter contract_hash");

    // Changing visibility or crate_name MUST change contract_hash.
    let mut f3 = f1.clone();
    f3.is_pub = false;
    assert_ne!(h1, contract_hash(&f3));

    let mut f4 = f1.clone();
    f4.crate_name = "other".to_string();
    assert_ne!(h1, contract_hash(&f4));
}

#[test]
fn crate_abi_hash_invariance_and_invalidation() {
    let mut prog = empty_program();
    prog.consts.push(ConstDecl {
        is_pub: true,
        crate_name: "net".to_string(),
        name: "MTU".to_string(),
        ty: Type::I64,
        value: int_expr(1500),
        span: sp(),
    });
    prog.structs.push(StructDecl {
        view_fields: Vec::new(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        is_pub: true,
        crate_name: "net".to_string(),
        name: "Packet".to_string(),
        fields: vec![
            ("len".to_string(), Type::I64),
            ("tag".to_string(), Type::U8),
        ],
        field_ranges: Vec::new(),
        defaults: vec![Some(int_expr(0)), None],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
    });
    prog.enums.push(EnumDecl {
        is_pub: true,
        crate_name: "net".to_string(),
        name: "Proto".to_string(),
        variants: vec![
            EnumVariantDecl {
                name: "Tcp".to_string(),
                discriminant: 6,
                payload: None,
            },
            EnumVariantDecl {
                name: "Udp".to_string(),
                discriminant: 17,
                payload: None,
            },
        ],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
    });
    prog.resources.push(ResourceDecl {
        is_pub: true,
        crate_name: "net".to_string(),
        name: "Socket".to_string(),
        states: vec!["Open".to_string(), "Closed".to_string()],
        span: sp(),
    });
    prog.type_aliases.push(TypeAlias {
        is_pub: true,
        crate_name: "net".to_string(),
        name: "Port".to_string(),
        base: Type::I64,
        refinement: Some(binop_expr(BinOp::Gt, var_expr("v"), int_expr(0))),
        span: sp(),
    });
    prog.functions.push(sample_fn(
        "net",
        true,
        "send",
        vec![Stmt {
            kind: StmtKind::Return(var_expr("x")),
            span: sp(),
        }],
    ));
    prog.functions.push(sample_fn(
        "net",
        false,
        "private_helper",
        vec![Stmt {
            kind: StmtKind::Return(int_expr(1)),
            span: sp(),
        }],
    ));

    let deps = BTreeMap::from([("core".to_string(), sha256_hex(b"core-abi-1"))]);
    let mut effs = BTreeSet::new();
    effs.insert("io".to_string());

    let base = crate_abi_hash("net", &prog, &deps, Some(&effs));
    assert_eq!(base.len(), 64);

    // 1. Editing private function body MUST NOT change crate_abi_hash!
    let mut p_priv_body = prog.clone();
    p_priv_body.functions[1].body = vec![Stmt {
        kind: StmtKind::Return(int_expr(42)),
        span: sp(),
    }];
    assert_eq!(
        base,
        crate_abi_hash("net", &p_priv_body, &deps, Some(&effs)),
        "private fn body edit must not invalidate crate_abi_hash"
    );

    // 2. Editing public function body (without contract change) MUST NOT change crate_abi_hash!
    let mut p_pub_body = prog.clone();
    p_pub_body.functions[0].body = vec![Stmt {
        kind: StmtKind::Return(binop_expr(BinOp::Add, var_expr("x"), int_expr(0))),
        span: sp(),
    }];
    assert_eq!(
        base,
        crate_abi_hash("net", &p_pub_body, &deps, Some(&effs)),
        "pub fn body-only edit must not invalidate crate_abi_hash"
    );

    // 3. Editing pub fn contract MUST invalidate crate_abi_hash!
    let mut p_pub_contract = prog.clone();
    p_pub_contract.functions[0]
        .requires
        .push(binop_expr(BinOp::Lt, var_expr("x"), int_expr(100)));
    assert_ne!(
        base,
        crate_abi_hash("net", &p_pub_contract, &deps, Some(&effs))
    );

    // 4. Editing pub struct default MUST invalidate crate_abi_hash!
    let mut p_struct_def = prog.clone();
    p_struct_def.structs[0].defaults[0] = Some(int_expr(64));
    assert_ne!(
        base,
        crate_abi_hash("net", &p_struct_def, &deps, Some(&effs))
    );

    // 5. Editing pub enum discriminant MUST invalidate crate_abi_hash!
    let mut p_enum_disc = prog.clone();
    p_enum_disc.enums[0].variants[1].discriminant = 18;
    assert_ne!(
        base,
        crate_abi_hash("net", &p_enum_disc, &deps, Some(&effs))
    );

    // 6. Editing pub const MUST invalidate crate_abi_hash!
    let mut p_const = prog.clone();
    p_const.consts[0].value = int_expr(9000);
    assert_ne!(base, crate_abi_hash("net", &p_const, &deps, Some(&effs)));

    // 7. Editing capability policy MUST invalidate crate_abi_hash!
    assert_ne!(base, crate_abi_hash("net", &prog, &deps, None));
    let empty_effs = BTreeSet::new();
    assert_ne!(
        cap_policy_hash(None),
        cap_policy_hash(Some(&empty_effs)),
        "unrestricted policy must differ from empty pure-only allowlist"
    );

    // 8. Editing dependency ABI MUST invalidate crate_abi_hash!
    let deps2 = BTreeMap::from([("core".to_string(), sha256_hex(b"core-abi-2"))]);
    assert_ne!(base, crate_abi_hash("net", &prog, &deps2, Some(&effs)));
}

#[test]
fn proof_unit_hash_covers_referenced_defs_new_ast_and_fail_closed_callees() {
    let mut prog = empty_program();
    prog.consts.push(ConstDecl {
        is_pub: false,
        crate_name: "app".to_string(),
        name: "BUF_N".to_string(),
        ty: Type::I64,
        value: int_expr(16),
        span: sp(),
    });
    prog.enums.push(EnumDecl {
        is_pub: false,
        crate_name: "app".to_string(),
        name: "Status".to_string(),
        variants: vec![
            EnumVariantDecl {
                name: "Ok".to_string(),
                discriminant: 0,
                payload: None,
            },
            EnumVariantDecl {
                name: "Err".to_string(),
                discriminant: 1,
                payload: None,
            },
        ],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
    });
    prog.structs.push(StructDecl {
        view_fields: Vec::new(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        is_pub: false,
        crate_name: "app".to_string(),
        name: "Frame".to_string(),
        fields: vec![
            (
                "buf".to_string(),
                Type::NamedArray(Box::new(Type::U8), "BUF_N".to_string()),
            ),
            ("status".to_string(), Type::Enum("Status".to_string())),
        ],
        field_ranges: Vec::new(),
        defaults: vec![None, None],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
    });

    let helper = sample_fn(
        "app",
        false,
        "helper",
        vec![Stmt {
            kind: StmtKind::Return(var_expr("x")),
            span: sp(),
        }],
    );
    let main_fn = FnDecl {
        is_lemma: false,
        is_ghost: false,
        ret_ownership: Ownership::Copy,
        is_pub: true,
        crate_name: "app".to_string(),
        name: "process".to_string(),
        params: vec![
            Param {
                name: "s".to_string(),
                ownership: Ownership::View,
                ty: Type::Slice(Box::new(Type::U8)),
                refinement: None,
                span: sp(),
            },
            Param {
                name: "f".to_string(),
                ownership: Ownership::Own,
                ty: Type::Struct("Frame".to_string()),
                refinement: None,
                span: sp(),
            },
        ],
        ret_ty: Type::I64,
        ret_refinement: None,
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        body: vec![
            Stmt {
                kind: StmtKind::Let {
                    name: "arr".to_string(),
                    ownership: Ownership::Copy,
                    ty: Type::NamedArray(Box::new(Type::U8), "BUF_N".to_string()),
                    refinement: None,
                    value: Expr {
                        kind: ExprKind::ArrayRepeatConst(
                            Box::new(int_expr(0)),
                            "BUF_N".to_string(),
                        ),
                        span: sp(),
                    },
                },
                span: sp(),
            },
            Stmt {
                kind: StmtKind::FieldAssign {
                    target: "f".to_string(),
                    fields: vec!["status".to_string()],
                    value: Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name: "Status".to_string(),
                            variant: "Ok".to_string(),
                            payload: None,
                            type_args: Vec::new(),
                        },
                        span: sp(),
                    },
                },
                span: sp(),
            },
            Stmt {
                kind: StmtKind::Return(Expr {
                    kind: ExprKind::Call {
                        callee: "helper".to_string(),
                        args: vec![Expr {
                            kind: ExprKind::Call {
                                callee: "min".to_string(),
                                args: vec![int_expr(1), int_expr(2)],
                                type_args: Vec::new(),
                            },
                            span: sp(),
                        }],
                        type_args: Vec::new(),
                    },
                    span: sp(),
                }),
                span: sp(),
            },
        ],
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_extern_c: false,
        span: sp(),
    };
    prog.functions.push(helper);
    prog.functions.push(main_fn.clone());

    let base = proof_unit_hash(&main_fn, &prog);
    assert_eq!(base.len(), 64);

    // Transitive enum discriminant edit invalidates proof_unit_hash!
    let mut prog_enum = prog.clone();
    prog_enum.enums[0].variants[1].discriminant = 42;
    assert_ne!(base, proof_unit_hash(&main_fn, &prog_enum));

    // Transitive const edit invalidates proof_unit_hash!
    let mut prog_const = prog.clone();
    prog_const.consts[0].value = int_expr(32);
    assert_ne!(base, proof_unit_hash(&main_fn, &prog_const));

    // Unresolved callee vs resolved callee produces different digest (fail-closed!).
    let mut prog_missing_callee = prog.clone();
    prog_missing_callee.functions.retain(|f| f.name != "helper");
    let unresolved_hash = proof_unit_hash(&main_fn, &prog_missing_callee);
    assert_ne!(base, unresolved_hash);

    // Two distinct unresolved callees must not collapse to the same hash!
    let mut f_unknown_a = sample_fn(
        "app",
        false,
        "caller",
        vec![Stmt {
            kind: StmtKind::Return(Expr {
                kind: ExprKind::Call {
                    callee: "missing_a".to_string(),
                    args: vec![],
                    type_args: Vec::new(),
                },
                span: sp(),
            }),
            span: sp(),
        }],
    );
    let mut f_unknown_b = f_unknown_a.clone();
    f_unknown_b.body[0].kind = StmtKind::Return(Expr {
        kind: ExprKind::Call {
            callee: "missing_b".to_string(),
            args: vec![],
            type_args: Vec::new(),
        },
        span: sp(),
    });
    assert_ne!(
        proof_unit_hash(&f_unknown_a, &empty_program()),
        proof_unit_hash(&f_unknown_b, &empty_program())
    );
    // Builtin callee vs user-defined callee of same structure is distinct too.
    f_unknown_a.body[0].kind = StmtKind::Return(Expr {
        kind: ExprKind::Call {
            callee: "min".to_string(),
            args: vec![int_expr(1), int_expr(2)],
            type_args: Vec::new(),
        },
        span: sp(),
    });
    assert_eq!(collect_fn_callees(&f_unknown_a), vec!["min".to_string()]);

    // Backward-compatible HashMap context still works.
    let mut cmap = HashMap::new();
    cmap.insert("helper".to_string(), contract_hash(&prog.functions[0]));
    assert_eq!(proof_unit_hash(&main_fn, &cmap).len(), 64);

    // proof_unit_hash_v2 incorporates target, cap_hash, and dep_abi_hashes.
    let cap1 = cap_policy_hash(None);
    let deps1 = BTreeMap::from([("core".to_string(), sha256_hex(b"v1"))]);
    let v2_linux = proof_unit_hash_v2(&main_fn, &prog, "linux-x64", &cap1, &deps1);
    let v2_wasm = proof_unit_hash_v2(&main_fn, &prog, "wasm32", &cap1, &deps1);
    let deps2 = BTreeMap::from([("core".to_string(), sha256_hex(b"v2"))]);
    let v2_dep2 = proof_unit_hash_v2(&main_fn, &prog, "linux-x64", &cap1, &deps2);
    assert_ne!(v2_linux, v2_wasm);
    assert_ne!(v2_linux, v2_dep2);
}

#[test]
fn proof_cache_save_fails_closed_when_locked() {
    let dir = unique_temp_dir("proof_cache_lock");
    let dir_str = dir.to_str().expect("utf-8 temp dir");

    let mut cache = ProofCache::load(dir_str);
    cache.mark_verified("h1".to_string());
    cache.save().expect("initial save succeeds");

    let loaded = ProofCache::load(dir_str);
    assert!(loaded.is_verified("h1"));

    // Hold lockfile to simulate contention; save MUST fail closed and NOT overwrite proofs.db!
    let lock_path = dir.join("proofs.db.lock");
    fs::write(&lock_path, "held").expect("create lockfile");

    let mut cache2 = ProofCache::load(dir_str);
    cache2.mark_verified("h2_should_not_persist".to_string());
    let err = cache2
        .save()
        .expect_err("save must return Err when lockfile is held");
    assert_eq!(err.kind(), io::ErrorKind::WouldBlock);

    // Verify proofs.db was untouched and lockfile was NOT deleted by the contender!
    assert!(lock_path.exists());
    let after = ProofCache::load(dir_str);
    assert!(after.is_verified("h1"));
    assert!(!after.is_verified("h2_should_not_persist"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn crate_proof_cache_atomic_sharded_persistence() {
    let dir = unique_temp_dir("crate_proof_cache");
    let cache_a = CrateProofCache::new(&dir, "aether_core");
    let cache_b = CrateProofCache::new(&dir, "aether_http");

    let h1 = sha256_hex(b"proof-1");
    let h2 = sha256_hex(b"proof-2");

    assert!(!cache_a.is_verified(&h1));
    cache_a.mark_verified(&h1).expect("mark h1");
    assert!(cache_a.is_verified(&h1));
    assert!(!cache_b.is_verified(&h1));

    // Exact sharded path: <cache_dir>/crates/<crate_name>/<proof_hash>.ok
    let expected_path = dir
        .join("crates")
        .join("aether_core")
        .join(format!("{}.ok", h1));
    assert!(expected_path.is_file());
    assert_eq!(cache_a.count_verified(), 1);

    // Fresh handle sees persisted entry immediately.
    let reloaded = CrateProofCache::new(&dir, "aether_core");
    assert!(reloaded.is_verified(&h1));

    // Reject path traversal attempts fail-closed.
    assert!(cache_a.mark_verified("../escape").is_err());
    assert!(!cache_a.is_verified("../escape"));
    let bad_crate = CrateProofCache::new(&dir, "../evil");
    assert!(bad_crate.mark_verified(&h2).is_err());

    // Parallel writes across threads to same and different crates succeed with zero locks.
    let dir_arc = std::sync::Arc::new(dir.clone());
    let mut handles = Vec::new();
    for tid in 0..8usize {
        let d = std::sync::Arc::clone(&dir_arc);
        handles.push(std::thread::spawn(move || {
            let c = CrateProofCache::new(d.as_path(), format!("crate_{}", tid % 2));
            for i in 0..10usize {
                let digest = sha256_hex(format!("t{}-fn{}", tid, i).as_bytes());
                c.mark_verified(&digest).expect("parallel mark_verified");
                assert!(c.is_verified(&digest));
            }
        }));
    }
    for handle in handles {
        handle.join().expect("thread join");
    }
    assert_eq!(CrateProofCache::new(&dir, "crate_0").count_verified(), 40);
    assert_eq!(CrateProofCache::new(&dir, "crate_1").count_verified(), 40);

    cache_a.clear().expect("clear shard");
    assert!(!cache_a.is_verified(&h1));
    assert_eq!(cache_a.count_verified(), 0);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn nested_field_assign_array_repeat_and_cyclic_defs_are_sound() {
    let mut prog = empty_program();
    // Cyclic structs and consts must terminate cleanly without infinite recursion.
    prog.structs.push(StructDecl {
        view_fields: Vec::new(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        is_pub: false,
        crate_name: "cyc".to_string(),
        name: "NodeA".to_string(),
        fields: vec![("b".to_string(), Type::Struct("NodeB".to_string()))],
        field_ranges: Vec::new(),
        defaults: vec![None],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
    });
    prog.structs.push(StructDecl {
        view_fields: Vec::new(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        is_pub: false,
        crate_name: "cyc".to_string(),
        name: "NodeB".to_string(),
        fields: vec![("a".to_string(), Type::Struct("NodeA".to_string()))],
        field_ranges: Vec::new(),
        defaults: vec![None],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
    });

    let mut f1 = sample_fn(
        "cyc",
        false,
        "nested",
        vec![
            Stmt {
                kind: StmtKind::FieldAssign {
                    target: "x".to_string(),
                    fields: vec!["a".to_string(), "b".to_string()],
                    value: Expr {
                        kind: ExprKind::ArrayRepeat(Box::new(int_expr(1)), 4),
                        span: sp(),
                    },
                },
                span: sp(),
            },
            Stmt {
                kind: StmtKind::Return(var_expr("x")),
                span: sp(),
            },
        ],
    );
    f1.params[0].ty = Type::Struct("NodeA".to_string());

    let mut f2 = f1.clone();
    f2.body[0].kind = StmtKind::FieldAssign {
        target: "x".to_string(),
        fields: vec!["ab".to_string()],
        value: Expr {
            kind: ExprKind::ArrayRepeat(Box::new(int_expr(1)), 4),
            span: sp(),
        },
    };

    let h1 = proof_unit_hash(&f1, &prog);
    let h2 = proof_unit_hash(&f2, &prog);
    assert_eq!(h1.len(), 64);
    assert_ne!(
        h1, h2,
        "nested field path ['a','b'] must differ from ['ab']"
    );
}

#[test]
fn proof_cache_merges_concurrent_entries_cleanly() {
    let dir = unique_temp_dir("proof_cache_merge");
    let dir_str = dir.to_str().expect("utf-8 temp dir");

    let mut c1 = ProofCache::load(dir_str);
    let mut c2 = ProofCache::load(dir_str);
    c1.mark_verified("digest_alpha".to_string());
    c2.mark_verified("digest_beta".to_string());

    c1.save().expect("c1 save");
    c2.save().expect("c2 save merges c1");

    let reloaded = ProofCache::load(dir_str);
    assert!(reloaded.is_verified("digest_alpha"));
    assert!(reloaded.is_verified("digest_beta"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn let_match_hashing_alpha_invariance_and_callee_collection() {
    let mut prog = empty_program();
    let helper_a = sample_fn(
        "m",
        false,
        "helper_a",
        vec![Stmt {
            kind: StmtKind::Return(var_expr("x")),
            span: sp(),
        }],
    );
    let helper_b = sample_fn(
        "m",
        false,
        "helper_b",
        vec![Stmt {
            kind: StmtKind::Return(var_expr("x")),
            span: sp(),
        }],
    );
    prog.functions.push(helper_a);
    prog.functions.push(helper_b);

    let make_fn = |local_name: &str, arm_callee: &str| {
        sample_fn(
            "m",
            true,
            "choose",
            vec![
                Stmt {
                    kind: StmtKind::LetMatch {
                        name: local_name.to_string(),
                        ownership: Ownership::Copy,
                        ty: Type::I64,
                        refinement: Some(binop_expr(BinOp::Ge, var_expr("v"), int_expr(0))),
                        scrutinee: var_expr("x"),
                        arms: vec![
                            MatchArm {
                                origin: Default::default(),
                                inout: false,
                                pattern: Some(int_expr(0)),
                                binding: None,
                                body: vec![Stmt {
                                    kind: StmtKind::Expr(Expr {
                                        kind: ExprKind::Call {
                                            callee: arm_callee.to_string(),
                                            args: vec![int_expr(1)],
                                            type_args: Vec::new(),
                                        },
                                        span: sp(),
                                    }),
                                    span: sp(),
                                }],
                            },
                            MatchArm {
                                origin: Default::default(),
                                inout: false,
                                pattern: None,
                                binding: None,
                                body: vec![Stmt {
                                    kind: StmtKind::Expr(Expr {
                                        kind: ExprKind::Call {
                                            callee: "helper_b".to_string(),
                                            args: vec![var_expr("x")],
                                            type_args: Vec::new(),
                                        },
                                        span: sp(),
                                    }),
                                    span: sp(),
                                }],
                            },
                        ],
                    },
                    span: sp(),
                },
                Stmt {
                    kind: StmtKind::Return(var_expr(local_name)),
                    span: sp(),
                },
            ],
        )
    };

    let f1 = make_fn("res", "helper_a");
    let f2 = make_fn("renamed_res", "helper_a");
    let f3 = make_fn("res", "helper_b");

    // Alpha-renaming the LetMatch binding MUST preserve proof_unit_hash.
    assert_eq!(proof_unit_hash(&f1, &prog), proof_unit_hash(&f2, &prog));
    // Changing an arm callee MUST invalidate proof_unit_hash.
    assert_ne!(proof_unit_hash(&f1, &prog), proof_unit_hash(&f3, &prog));
    // collect_fn_callees MUST collect callees inside LetMatch arms.
    assert_eq!(
        collect_fn_callees(&f1),
        vec!["helper_a".to_string(), "helper_b".to_string()]
    );

    // Editing the contract of a callee invoked inside a LetMatch arm MUST invalidate hash!
    let mut prog_edited = prog.clone();
    prog_edited.functions[0]
        .ensures
        .push(binop_expr(BinOp::Lt, var_expr("ret"), int_expr(100)));
    assert_ne!(
        proof_unit_hash(&f1, &prog),
        proof_unit_hash(&f1, &prog_edited)
    );
}

#[test]
fn struct_default_callee_collected_before_callees_section() {
    let mut prog = empty_program();
    let default_fn = sample_fn(
        "cfg",
        false,
        "default_port",
        vec![Stmt {
            kind: StmtKind::Return(int_expr(8080)),
            span: sp(),
        }],
    );
    prog.functions.push(default_fn);
    prog.structs.push(StructDecl {
        view_fields: Vec::new(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        is_pub: true,
        crate_name: "cfg".to_string(),
        name: "Config".to_string(),
        fields: vec![("port".to_string(), Type::I64)],
        field_ranges: Vec::new(),
        defaults: vec![Some(Expr {
            kind: ExprKind::Call {
                callee: "default_port".to_string(),
                args: vec![int_expr(0)],
                type_args: Vec::new(),
            },
            span: sp(),
        })],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
    });

    let mut user = sample_fn(
        "cfg",
        true,
        "use_cfg",
        vec![Stmt {
            kind: StmtKind::Return(int_expr(0)),
            span: sp(),
        }],
    );
    user.params[0].ty = Type::Struct("Config".to_string());
    user.params[0].refinement = None;
    prog.functions.push(user.clone());

    let base_proof = proof_unit_hash(&user, &prog);

    // Editing ONLY `default_port`'s implementation body MUST NOT invalidate `user`'s proof hash.
    let mut prog_body_edit = prog.clone();
    prog_body_edit.functions[0].body = vec![Stmt {
        kind: StmtKind::Return(int_expr(9090)),
        span: sp(),
    }];
    assert_eq!(base_proof, proof_unit_hash(&user, &prog_body_edit));

    // Editing `default_port`'s contract (`ens`) MUST invalidate `user`'s proof hash because
    // `default_port` is called inside `Config`'s default expression!
    let mut prog_contract_edit = prog.clone();
    prog_contract_edit.functions[0].ensures.push(binop_expr(
        BinOp::Le,
        var_expr("ret"),
        int_expr(65535),
    ));
    assert_ne!(
        base_proof,
        proof_unit_hash(&user, &prog_contract_edit),
        "callee inside struct default must be collected before hashing CALLEES"
    );
}

#[test]
fn crate_abi_hash_transitively_hashes_referenced_consts_enums_defaults_and_contracts() {
    let mut prog = empty_program();
    prog.consts.push(ConstDecl {
        is_pub: false,
        crate_name: "lib".to_string(),
        name: "LIMIT".to_string(),
        ty: Type::I64,
        value: int_expr(100),
        span: sp(),
    });
    prog.enums.push(EnumDecl {
        is_pub: false,
        crate_name: "lib".to_string(),
        name: "Mode".to_string(),
        variants: vec![
            EnumVariantDecl {
                name: "Fast".to_string(),
                discriminant: 1,
                payload: None,
            },
            EnumVariantDecl {
                name: "Safe".to_string(),
                discriminant: 2,
                payload: None,
            },
        ],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
    });
    let helper = sample_fn(
        "lib",
        false,
        "def_val",
        vec![Stmt {
            kind: StmtKind::Return(int_expr(5)),
            span: sp(),
        }],
    );
    prog.functions.push(helper);
    prog.structs.push(StructDecl {
        view_fields: Vec::new(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        is_pub: true,
        crate_name: "lib".to_string(),
        name: "Opts".to_string(),
        fields: vec![("v".to_string(), Type::I64)],
        field_ranges: Vec::new(),
        defaults: vec![Some(Expr {
            kind: ExprKind::Call {
                callee: "def_val".to_string(),
                args: vec![int_expr(0)],
                type_args: Vec::new(),
            },
            span: sp(),
        })],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
    });
    let mut pub_fn = sample_fn(
        "lib",
        true,
        "api",
        vec![Stmt {
            kind: StmtKind::Return(var_expr("x")),
            span: sp(),
        }],
    );
    pub_fn
        .requires
        .push(binop_expr(BinOp::Lt, var_expr("x"), var_expr("LIMIT")));
    pub_fn.requires.push(binop_expr(
        BinOp::Ne,
        var_expr("x"),
        Expr {
            kind: ExprKind::EnumVariant {
                enum_name: "Mode".to_string(),
                variant: "Fast".to_string(),
                payload: None,
                type_args: Vec::new(),
            },
            span: sp(),
        },
    ));
    prog.functions.push(pub_fn);

    let deps = BTreeMap::new();
    let base = crate_abi_hash("lib", &prog, &deps, None);

    // Editing referenced const value MUST invalidate crate_abi_hash.
    let mut p_const = prog.clone();
    p_const.consts[0].value = int_expr(200);
    assert_ne!(base, crate_abi_hash("lib", &p_const, &deps, None));

    // Editing referenced enum discriminant MUST invalidate crate_abi_hash.
    let mut p_enum = prog.clone();
    p_enum.enums[0].variants[0].discriminant = 99;
    assert_ne!(base, crate_abi_hash("lib", &p_enum, &deps, None));

    // Editing body of function called by pub struct default MUST NOT invalidate crate_abi_hash.
    let mut p_helper_body = prog.clone();
    p_helper_body.functions[0].body = vec![Stmt {
        kind: StmtKind::Return(int_expr(77)),
        span: sp(),
    }];
    assert_eq!(base, crate_abi_hash("lib", &p_helper_body, &deps, None));

    // Editing contract of function called by pub struct default MUST invalidate crate_abi_hash.
    let mut p_helper_contract = prog.clone();
    p_helper_contract.functions[0].ensures.push(binop_expr(
        BinOp::Lt,
        var_expr("ret"),
        int_expr(50),
    ));
    assert_ne!(base, crate_abi_hash("lib", &p_helper_contract, &deps, None));
}

#[test]
fn payload_enum_abi_hash_and_transitive_proof_unit_hash() {
    let mut prog = empty_program();
    prog.structs.push(StructDecl {
        view_fields: Vec::new(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        is_pub: true,
        crate_name: "ev".to_string(),
        name: "Delta".to_string(),
        fields: vec![("dx".to_string(), Type::I64)],
        field_ranges: Vec::new(),
        defaults: vec![Some(int_expr(0))],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
    });
    prog.enums.push(EnumDecl {
        is_pub: true,
        crate_name: "ev".to_string(),
        name: "Event".to_string(),
        variants: vec![
            EnumVariantDecl {
                name: "Idle".to_string(),
                discriminant: 0,
                payload: None,
            },
            EnumVariantDecl {
                name: "Move".to_string(),
                discriminant: 1,
                payload: Some(Type::Struct("Delta".to_string())),
            },
        ],
        span: sp(),
        type_params: Vec::new(),
        mono_origin: None,
    });

    let deps = BTreeMap::new();
    let base_abi = crate_abi_hash("ev", &prog, &deps, None);

    // 1. Changing a variant's payload type MUST change crate_abi_hash.
    let mut prog_diff_payload = prog.clone();
    prog_diff_payload.enums[0].variants[1].payload = Some(Type::I64);
    assert_ne!(
        base_abi,
        crate_abi_hash("ev", &prog_diff_payload, &deps, None),
        "changing enum variant payload type must invalidate crate_abi_hash"
    );

    // 2. Removing a variant's payload MUST change crate_abi_hash.
    let mut prog_no_payload = prog.clone();
    prog_no_payload.enums[0].variants[1].payload = None;
    assert_ne!(
        base_abi,
        crate_abi_hash("ev", &prog_no_payload, &deps, None),
        "removing enum variant payload must invalidate crate_abi_hash"
    );

    // 3. Editing a struct transitively referenced by an enum variant payload MUST invalidate
    // BOTH crate_abi_hash and proof_unit_hash!
    let make_matcher = |bind_name: &str, callee_in_payload: &str| {
        let mut f = sample_fn(
            "ev",
            true,
            "handle",
            vec![
                Stmt {
                    kind: StmtKind::Let {
                        name: "ev_val".to_string(),
                        ownership: Ownership::Copy,
                        ty: Type::Enum("Event".to_string()),
                        refinement: None,
                        value: Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name: "Event".to_string(),
                                variant: "Move".to_string(),
                                payload: Some(Box::new(Expr {
                                    kind: ExprKind::StructLit {
                                        name: "Delta".to_string(),
                                        fields: vec![(
                                            "dx".to_string(),
                                            Expr {
                                                kind: ExprKind::Call {
                                                    callee: callee_in_payload.to_string(),
                                                    args: vec![var_expr("x")],
                                                    type_args: Vec::new(),
                                                },
                                                span: sp(),
                                            },
                                        )],
                                        type_args: Vec::new(),
                                    },
                                    span: sp(),
                                })),
                                type_args: Vec::new(),
                            },
                            span: sp(),
                        },
                    },
                    span: sp(),
                },
                Stmt {
                    kind: StmtKind::Match {
                        scrutinee: var_expr("ev_val"),
                        arms: vec![
                            MatchArm {
                                origin: Default::default(),
                                inout: false,
                                pattern: Some(Expr {
                                    kind: ExprKind::EnumVariant {
                                        enum_name: "Event".to_string(),
                                        variant: "Move".to_string(),
                                        payload: None,
                                        type_args: Vec::new(),
                                    },
                                    span: sp(),
                                }),
                                binding: Some(bind_name.to_string()),
                                body: vec![Stmt {
                                    kind: StmtKind::Return(Expr {
                                        kind: ExprKind::FieldAccess(
                                            Box::new(var_expr(bind_name)),
                                            "dx".to_string(),
                                        ),
                                        span: sp(),
                                    }),
                                    span: sp(),
                                }],
                            },
                            MatchArm {
                                origin: Default::default(),
                                inout: false,
                                pattern: None,
                                binding: None,
                                body: vec![Stmt {
                                    kind: StmtKind::Return(int_expr(0)),
                                    span: sp(),
                                }],
                            },
                        ],
                    },
                    span: sp(),
                },
            ],
        );
        f.params[0].refinement = None;
        f
    };

    let helper = sample_fn(
        "ev",
        false,
        "compute_dx",
        vec![Stmt {
            kind: StmtKind::Return(var_expr("x")),
            span: sp(),
        }],
    );
    prog.functions.push(helper);

    let f1 = make_matcher("d", "compute_dx");
    let f2 = make_matcher("renamed_delta", "compute_dx");
    let f3 = make_matcher("d", "fs.read");

    // Alpha-renaming MatchArm.binding MUST preserve proof_unit_hash!
    assert_eq!(
        proof_unit_hash(&f1, &prog),
        proof_unit_hash(&f2, &prog),
        "MatchArm.binding must be alpha-normalized"
    );
    // Changing payload expression MUST invalidate proof_unit_hash!
    assert_ne!(proof_unit_hash(&f1, &prog), proof_unit_hash(&f3, &prog));
    // collect_fn_callees MUST collect callees inside EnumVariant.payload!
    assert_eq!(collect_fn_callees(&f1), vec!["compute_dx".to_string()]);

    // Transitive edit of struct referenced ONLY via enum variant payload MUST invalidate proof_unit_hash!
    let mut only_enum_fn = sample_fn(
        "ev",
        true,
        "inspect",
        vec![Stmt {
            kind: StmtKind::Return(int_expr(0)),
            span: sp(),
        }],
    );
    only_enum_fn.params[0].ty = Type::Enum("Event".to_string());
    only_enum_fn.params[0].refinement = None;

    let h_enum_base = proof_unit_hash(&only_enum_fn, &prog);
    let mut prog_struct_edit = prog.clone();
    prog_struct_edit.structs[0].fields[0].1 = Type::U8;
    assert_ne!(
        h_enum_base,
        proof_unit_hash(&only_enum_fn, &prog_struct_edit),
        "editing struct transitively referenced by enum variant payload must invalidate proof_unit_hash"
    );
    assert_ne!(
        base_abi,
        crate_abi_hash("ev", &prog_struct_edit, &deps, None),
        "editing struct transitively referenced by pub enum payload must invalidate crate_abi_hash"
    );
}

#[test]
fn fs_and_net_namespaces_recognized_as_builtins() {
    assert!(is_builtin_callee("fs.open"));
    assert!(is_builtin_callee("fs.read"));
    assert!(is_builtin_callee("fs.write"));
    assert!(is_builtin_callee("fs.close"));
    assert!(is_builtin_callee("net.socket"));
    assert!(is_builtin_callee("net.connect"));
    assert!(is_builtin_callee("net.send"));
    assert!(is_builtin_callee("net.recv"));
    assert!(is_builtin_callee("io.println"));
    assert!(is_builtin_callee("os.syscall6"));
    assert!(is_builtin_callee("mem.alloc"));
    assert!(is_builtin_callee("str.len"));
    assert!(is_builtin_callee("clock.now_ns"));
    assert!(is_builtin_callee("hw.rdtsc"));
    assert!(is_builtin_callee("slice.len"));
    assert!(is_builtin_callee("min"));
    assert!(!is_builtin_callee("user_fn"));
    assert!(!is_builtin_callee("fs_custom"));
    assert!(!is_builtin_callee("net_custom"));

    // Verify fs.* and net.* are hashed as builtins, never UNRESOLVED, and remain distinct.
    let make_call = |callee: &str| {
        sample_fn(
            "sys",
            false,
            "run",
            vec![Stmt {
                kind: StmtKind::Return(Expr {
                    kind: ExprKind::Call {
                        callee: callee.to_string(),
                        args: vec![int_expr(1)],
                        type_args: Vec::new(),
                    },
                    span: sp(),
                }),
                span: sp(),
            }],
        )
    };
    let f_fs = make_call("fs.open");
    let f_net = make_call("net.connect");
    let empty = empty_program();
    assert_ne!(
        proof_unit_hash(&f_fs, &empty),
        proof_unit_hash(&f_net, &empty)
    );
}

#[test]
fn crate_proof_cache_rejects_traversal_in_clear_and_count_verified() {
    let dir = unique_temp_dir("crate_cache_traversal");
    // Seed a sentinel file and `.ok` file directly in `dir` so `dir/crates/..` resolves to `dir`.
    let sentinel = dir.join("keep_me.ok");
    fs::write(&sentinel, "sentinel").expect("write sentinel");
    fs::create_dir_all(dir.join("crates")).expect("create crates dir");

    let evil = CrateProofCache::new(&dir, "..");
    assert_eq!(
        evil.count_verified(),
        0,
        "unsafe crate_name must return 0 without inspecting parent dir"
    );
    let err = evil
        .clear()
        .expect_err("clear() with '..' must fail with InvalidInput");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    assert!(dir.exists(), "parent dir must not be deleted");
    assert!(
        sentinel.is_file(),
        "sentinel file in parent dir must remain intact"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn proof_cache_save_propagates_permission_denied_instead_of_would_block() {
    use std::os::unix::fs::PermissionsExt;

    let dir = unique_temp_dir("proof_cache_ro");
    let dir_str = dir.to_str().expect("utf-8 temp dir");

    let mut cache = ProofCache::load(dir_str);
    cache.mark_verified("h_ro".to_string());

    // Make cache directory read-only so creating proofs.db.lock fails with PermissionDenied.
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o555)).expect("chmod 0555");
    let res = cache.save();
    // Restore write permission immediately before assertions so cleanup always succeeds.
    let _ = fs::set_permissions(&dir, fs::Permissions::from_mode(0o755));

    let err = res.expect_err("save in read-only directory must fail");
    assert_eq!(
        err.kind(),
        io::ErrorKind::PermissionDenied,
        "must return PermissionDenied instead of masking as WouldBlock"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_cache_save_recovers_stale_lockfile() {
    let dir = unique_temp_dir("proof_cache_stale_lock");
    let dir_str = dir.to_str().expect("utf-8 temp dir");

    let lock_path = dir.join("proofs.db.lock");
    let lock_file = fs::File::create(&lock_path).expect("create stale lockfile");
    let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(60);
    lock_file
        .set_modified(old_time)
        .expect("backdate stale lockfile mtime");
    drop(lock_file);

    let mut cache = ProofCache::load(dir_str);
    cache.mark_verified("h_recovered".to_string());
    cache
        .save()
        .expect("save must recover lockfile older than 30s");

    assert!(
        !lock_path.exists(),
        "lockfile guard must clean up lockfile after save"
    );
    let reloaded = ProofCache::load(dir_str);
    assert!(reloaded.is_verified("h_recovered"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_cache_load_empty_dir_does_not_target_root_proofs_db() {
    let cache = ProofCache::load("");
    assert_ne!(cache.path, "/proofs.db");
    assert_eq!(cache.path, "proofs.db");
}

#[test]
fn test_fn_decreases_affects_contract_and_proof_hash() {
    let mut prog = empty_program();
    prog.consts.push(ConstDecl {
        is_pub: false,
        crate_name: "term".to_string(),
        name: "DEC_OFFSET".to_string(),
        ty: Type::I64,
        value: int_expr(1),
        span: sp(),
    });

    let make_fn = |param_name: &str, decreases: Option<Expr>| {
        let mut f = sample_fn(
            "term",
            true,
            "countdown",
            vec![Stmt {
                kind: StmtKind::Return(var_expr(param_name)),
                span: sp(),
            }],
        );
        f.params[0].name = param_name.to_string();
        f.decreases = decreases;
        f
    };

    let f_none = make_fn("x", None);
    let f_dec_x = make_fn("x", Some(var_expr("x")));
    let f_dec_x_plus_1 = make_fn(
        "x",
        Some(binop_expr(BinOp::Add, var_expr("x"), int_expr(1))),
    );
    let f_dec_renamed = make_fn("n", Some(var_expr("n")));
    let f_dec_const = make_fn(
        "x",
        Some(binop_expr(
            BinOp::Add,
            var_expr("x"),
            var_expr("DEC_OFFSET"),
        )),
    );

    let cap = cap_policy_hash(None);
    let deps = BTreeMap::from([("core".to_string(), sha256_hex(b"abi-v1"))]);

    assert_ne!(contract_hash(&f_none), contract_hash(&f_dec_x));
    assert_ne!(contract_hash(&f_dec_x), contract_hash(&f_dec_x_plus_1));

    assert_ne!(
        proof_unit_hash(&f_none, &prog),
        proof_unit_hash(&f_dec_x, &prog)
    );
    assert_ne!(
        proof_unit_hash_v2(&f_none, &prog, "linux-x64", &cap, &deps),
        proof_unit_hash_v2(&f_dec_x, &prog, "linux-x64", &cap, &deps)
    );
    assert_ne!(
        proof_unit_hash_v2(&f_dec_x, &prog, "linux-x64", &cap, &deps),
        proof_unit_hash_v2(&f_dec_x_plus_1, &prog, "linux-x64", &cap, &deps)
    );

    assert_eq!(contract_hash(&f_dec_x), contract_hash(&f_dec_renamed));
    assert_eq!(
        proof_unit_hash(&f_dec_x, &prog),
        proof_unit_hash(&f_dec_renamed, &prog)
    );
    assert_eq!(
        proof_unit_hash_v2(&f_dec_x, &prog, "linux-x64", &cap, &deps),
        proof_unit_hash_v2(&f_dec_renamed, &prog, "linux-x64", &cap, &deps)
    );

    let mut prog_base = prog.clone();
    prog_base.functions.push(f_dec_const.clone());
    let mut prog_const_changed = prog_base.clone();
    prog_const_changed.consts[0].value = int_expr(2);

    assert_ne!(
        proof_unit_hash_v2(&f_dec_const, &prog_base, "linux-x64", &cap, &deps),
        proof_unit_hash_v2(&f_dec_const, &prog_const_changed, "linux-x64", &cap, &deps)
    );
    assert_ne!(
        crate_abi_hash("term", &prog_base, &deps, None),
        crate_abi_hash("term", &prog_const_changed, &deps, None)
    );
}
