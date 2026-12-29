use word_ast::ast::Program;
use word_ir::*;
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_to_ir, lower_program, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .expect("parse")
}

fn lower(src: &str) -> Result<IrModule, String> {
    lower_program(&parse(src), LowerOptions::default())
}

fn verified(src: &str) -> IrModule {
    let m = lower(src).unwrap_or_else(|e| panic!("lower: {}", e));
    verify_module(&m).unwrap_or_else(|e| panic!("verify: {:?}\n{}", e, format_module(&m)));
    m
}

fn run(src: &str) -> (i64, Vec<i64>) {
    let plain = verified(src);
    let before = interpret_entry(&plain)
        .unwrap_or_else(|e| panic!("interp: {}\n{}", e, format_module(&plain)));
    let opt = compile_to_ir(&parse(src), LowerOptions::default()).expect("compile");
    let after = interpret_entry(&opt)
        .unwrap_or_else(|e| panic!("interp opt: {}\n{}", e, format_module(&opt)));
    assert_eq!(before.ret, after.ret, "{}", format_module(&opt));
    assert_eq!(before.stdout, after.stdout, "{}", format_module(&opt));
    let InterpVal::Scalar(v) = after.ret else {
        panic!("non-scalar result {:?}", after.ret)
    };
    let out = String::from_utf8(after.stdout).expect("utf8");
    (v, out.lines().map(|l| l.parse().expect("number")).collect())
}

fn lower_err(src: &str) -> String {
    match lower(src) {
        Ok(m) => panic!("expected lowering to fail:\n{}", format_module(&m)),
        Err(e) => e,
    }
}

fn insts<'a>(m: &'a IrModule, name: &str) -> Vec<&'a Inst> {
    let id = m.fn_index[name];
    m.functions[id.0 as usize]
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .collect()
}

fn kinds(m: &IrModule, name: &str) -> Vec<IntrinsicKind> {
    insts(m, name)
        .iter()
        .filter_map(|i| match i {
            Inst::Intrinsic { kind, .. } => Some(*kind),
            _ => None,
        })
        .collect()
}

const TRACED: &str = r#"
    struct T { id: i64 }
    drop T(self) eff { io } { io.println(self.id); }
"#;

#[test]
fn mem_scalars_round_trip_with_their_widths() {
    let (r, t) = run(r#"
        enum Color { Red = 1, Blue = 2 }
        fn main() -> i64 eff { mem, raw_mem, io } {
            let p = mem.alloc(128);
            mem.put::<i64>(p, 0, 41);
            mem.put::<i8>(p, 8, -5);
            mem.put::<u16>(p, 16, 65535);
            mem.put::<u32>(p, 24, 4000000000);
            mem.put::<bool>(p, 32, true);
            mem.put::<f64>(p, 40, 2.5);
            mem.put::<f32>(p, 48, 1.5);
            mem.put::<Color>(p, 56, Color::Blue);
            mem.put::<i32>(p, 64, -70000);
            io.println(mem.copy::<i8>(p, 8) as i64);
            io.println(mem.take::<u16>(p, 16) as i64);
            io.println(mem.copy::<u32>(p, 24) as i64);
            if mem.copy::<bool>(p, 32) { io.println(1); }
            io.println((mem.copy::<f64>(p, 40) * 4.0) as i64);
            io.println((mem.copy::<f32>(p, 48) * 4.0) as i64);
            let c = mem.copy::<Color>(p, 56);
            match c { Color::Blue => { io.println(2); } Color::Red => { io.println(1); } }
            io.println(mem.copy::<i32>(p, 64) as i64);
            let r = mem.copy::<i64>(p, 0) + 1;
            mem.free(p, 128);
            ret r;
        }
    "#);
    assert_eq!(r, 42);
    assert_eq!(t, [-5, 65535, 4000000000, 1, 10, 6, 2, -70000]);
}

#[test]
fn mem_aggregates_are_copied_out_of_raw_memory() {
    let (r, t) = run(r#"
        struct P { a: i64, b: i32 }
        enum E { None, Some(P) }
        fn main() -> i64 eff { mem, raw_mem, io } {
            let p = mem.alloc(128);
            mem.put::<P>(p, 0, P { a: 7, b: 3 });
            let x = mem.copy::<P>(p, 0);
            mem.put::<i64>(p, 0, 100);
            io.println(x.a);
            io.println(mem.copy::<P>(p, 0).a);
            mem.put::<E>(p, 32, E::Some(x));
            let e = mem.take::<E>(p, 32);
            mem.put::<E>(p, 32, E::None);
            match e { E::Some(v) => { io.println(v.a + v.b as i64); } E::None => { io.println(0); } }
            mem.put::<[u8; 3]>(p, 80, [1, 2, 3]);
            let arr = mem.copy::<[u8; 3]>(p, 80);
            io.println(arr[2] as i64);
            mem.free(p, 128);
            ret 0;
        }
    "#);
    assert_eq!(r, 0);
    assert_eq!(t, [7, 100, 10, 3]);
}

#[test]
fn size_of_is_the_slice_stride() {
    let (_, t) = run(r#"
        struct P { a: i64, b: i32 }
        enum E { None, Some(P) }
        fn main() -> i64 eff { mem, raw_mem, io } {
            io.println(mem.size_of::<u8>());
            io.println(mem.size_of::<i16>());
            io.println(mem.size_of::<bool>());
            io.println(mem.size_of::<P>());
            io.println(mem.size_of::<E>());
            let p = mem.alloc(64);
            mem.put::<P>(p, mem.size_of::<P>(), P { a: 9, b: 0 });
            let s = mem.slice::<P>(p, 0, 2);
            io.println(s[1].a);
            mem.free(p, 64);
            ret 0;
        }
    "#);
    assert_eq!(t, [1, 2, 8, 16, 24, 9]);
}

#[test]
fn move_bytes_is_overlap_safe_and_atomics_return_the_old_value() {
    let (_, t) = run(r#"
        fn main() -> i64 eff { mem, raw_mem, sync, io } {
            let p = mem.alloc(64);
            mem.put::<i64>(p, 0, 1);
            mem.put::<i64>(p, 8, 2);
            mem.move_bytes(p, 8, p, 0, 16);
            io.println(mem.copy::<i64>(p, 8));
            io.println(mem.copy::<i64>(p, 16));
            atomic.store(p, 32, 5);
            io.println(atomic.fetch_add(p, 32, 3));
            io.println(atomic.cas(p, 32, 8, 20));
            io.println(atomic.cas(p, 32, 8, 30));
            io.println(atomic.load(p, 32));
            mem.free(p, 64);
            ret 0;
        }
    "#);
    assert_eq!(t, [1, 2, 5, 8, 20, 20]);
}

#[test]
fn sync_calls_use_byte_offsets_and_survive_optimization() {
    let src = "fn main() -> i64 eff { mem, raw_mem, sync, diverge } {
        let p = mem.alloc(16);
        atomic.store(p, 0, 7);
        atomic.store(p, 8, 9);
        sync.wait(p, 8, 7);
        sync.wake_one(p, 8);
        let v = atomic.load(p, 8);
        mem.free(p, 16);
        ret v;
    }";
    assert_eq!(run(src).0, 9);
    let m = compile_to_ir(&parse(src), LowerOptions::default()).unwrap();
    let text = format_module(&m);
    assert!(text.contains("intrinsic sync_wait("), "{text}");
    assert!(text.contains("intrinsic sync_wake_one("), "{text}");
}

#[test]
fn sync_calls_reject_wrong_source_arity() {
    for call in [
        "sync.wait(0, 0)",
        "sync.wait(0, 0, 0, 0)",
        "sync.wake_one(0)",
        "sync.wake_one(0, 0, 0)",
    ] {
        let err = lower_err(&format!("fn main() -> i64 {{ {call}; ret 0; }}"));
        assert!(err.contains("wrong number of arguments"), "{call}: {err}");
    }
}

#[test]
fn put_moves_the_source_and_take_owns_the_result() {
    let src = format!(
        "{TRACED}
        fn main() -> i64 eff {{ mem, raw_mem, io }} {{
            let p = mem.alloc(64);
            let a = T {{ id: 1 }};
            mem.put::<T>(p, 0, a);
            mem.put::<T>(p, 8, T {{ id: 2 }});
            io.println(100);
            if true {{ let b = mem.take::<T>(p, 0); io.println(101); }}
            mem.take::<T>(p, 8);
            io.println(102);
            mem.free(p, 64);
            ret 0;
        }}"
    );
    assert_eq!(run(&src).1, [100, 101, 1, 2, 102]);
}

#[test]
fn raw_memory_type_restrictions_fail_closed() {
    let head = "struct S { s: Slice<u8> } struct T { id: i64 } drop T(self) { }";
    for (stmt, code) in [
        ("mem.put::<S>(p, 0, S { s: \"x\" });", "E_STACK_ESCAPE"),
        ("let x = mem.copy::<T>(p, 0);", "E_COPY_MOVE_ONLY"),
        ("mem.put::<File@Open>(p, 0, 1);", "E_RESOURCE_LEAK"),
    ] {
        let e = lower_err(&format!(
            "{head} fn main() -> i64 {{ let p = mem.alloc(64); {stmt} ret 0; }}"
        ));
        assert!(e.contains(code), "{stmt}: {e}");
    }
}

const HOLDER: &str = r#"
    struct P { a: i64, b: i64 }
    struct Holder { p: P, n: i64, s: Slice<u8> }
    fn first(view h: Holder) -> view P { ret h.p; }
    fn again(view h: Holder) -> view P { ret first(h); }
    fn count(view h: Holder) -> view i64 { ret h.n; }
    fn text(view h: Holder) -> view Slice<u8> { ret h.s; }
    fn sum(view p: P) -> i64 { ret p.a + p.b; }
    fn id(view n: i64) -> i64 { ret n; }
    fn size(view s: Slice<u8>) -> i64 { ret slice.len(s); }
    fn elem(p: i64, i: i64) -> inout i64 eff { mem, raw_mem } { ret mem.place::<i64>(p, i * 8); }
    fn elem2(p: i64) -> inout i64 eff { mem, raw_mem } { ret elem(p, 1); }
    fn bump(inout x: i64) { x = x + 1; }
"#;

#[test]
fn view_projections_pass_pointers_and_read_fields() {
    let src = format!(
        "{HOLDER}
        fn main() -> i64 eff {{ io }} {{
            let h = Holder {{ p: P {{ a: 30, b: 12 }}, n: 7, s: \"word\" }};
            io.println(sum(first(h)));
            io.println(sum(again(h)));
            io.println(first(h).b);
            io.println(id(count(h)));
            io.println(size(text(h)));
            io.println(slice.len(text(h)));
            io.println(text(h).len);
            ret 0;
        }}"
    );
    assert_eq!(run(&src).1, [42, 42, 12, 7, 4, 4, 4]);
    let m = verified(&src);
    let first = &m.functions[m.fn_index["first"].0 as usize];
    assert_eq!(first.ret_ty, IrRetTy::Scalar(IrType::Ptr));
}

#[test]
fn inout_projections_write_element_memory() {
    let (_, t) = run(&format!(
        "{HOLDER}
        fn main() -> i64 eff {{ mem, raw_mem, io }} {{
            let p = mem.alloc(32);
            mem.put::<i64>(p, 8, 10);
            bump(elem(p, 1));
            bump(elem2(p));
            bump(mem.place::<i64>(p, 8));
            io.println(mem.copy::<i64>(p, 8));
            mem.free(p, 32);
            ret 0;
        }}"
    ));
    assert_eq!(t, [13]);
}

#[test]
fn projections_outside_borrow_positions_are_rejected() {
    for stmt in [
        "let own x = first(h);",
        "let inout x = first(h);",
        "first(h);",
        "let y = take(first(h));",
        "let z = Wrap { p: first(h) };",
        "bump(first(h).a); bump_p(first(h));",
        "let a = mem.place::<i64>(0, 0);",
    ] {
        let e = lower_err(&format!(
            "{HOLDER}
            struct Wrap {{ p: P }}
            fn take(own p: P) -> i64 {{ ret p.a; }}
            fn bump_p(inout p: P) {{ p.a = 1; }}
            fn main() -> i64 {{
                let h = Holder {{ p: P {{ a: 1, b: 2 }}, n: 0, s: \"\" }};
                {stmt}
                ret 0;
            }}"
        ));
        assert!(e.contains("E_STACK_ESCAPE"), "{stmt}: {e}");
    }
}

#[test]
fn projections_of_local_storage_are_rejected() {
    for f in [
        "fn bad(view n: i64) -> view i64 { ret n; }",
        "fn bad(own p: P) -> view P { ret p; }",
        "fn bad(view p: P) -> view P { let q = P { a: 1, b: 2 }; ret q; }",
        "fn bad(view p: P) -> view P { let q = Holder { p: P { a: 1, b: 2 }, n: 0, s: \"\" }; ret first(q); }",
        "fn bad(view s: Slice<u8>) -> view Slice<u8> { ret s; }",
        "fn bad(view p: P) -> inout i64 { ret p.a; }",
        "fn bad(inout p: P) -> inout i64 { let q = P { a: 1, b: 2 }; ret q.a; }",
        "fn bad(view p: P) -> view i64 { let q = P { a: 1, b: 2 }; let view a = q.a; ret a; }",
    ] {
        let e = lower_err(&format!("{HOLDER} pub {f}"));
        assert!(e.contains("E_STACK_ESCAPE"), "{f}: {e}");
    }
}

#[test]
fn indexing_is_not_a_field_path_for_a_view_return() {
    let e = lower_err(
        "struct B { items: [i64; 3] }
         fn at(view b: B) -> view i64 { ret b.items[0]; }
         pub fn keep() -> i64 { let b = B { items: [1; 3] }; ret id(at(b)); }
         fn id(view n: i64) -> i64 { ret n; }",
    );
    assert!(e.contains("E_STACK_ESCAPE"), "{e}");
}

#[test]
fn old_is_rejected_in_a_body() {
    let e = lower_err("fn main() -> i64 { let x = 1; ret old(x); }");
    assert!(e.contains("E_OLD_POSITION"), "{e}");
}

const WORKERS: &str = r#"
    struct Job { a: i64, b: i64 }
    fn twice(x: i64) -> i64 { ret x * 2; }
    fn add(own j: Job) -> i64 { ret j.a + j.b; }
    fn small(x: u8) -> i64 { ret x as i64; }
"#;

#[test]
fn spawn_uses_one_trampoline_per_target_and_join_returns_its_result() {
    let src = format!(
        "{WORKERS}
        fn main() -> i64 eff {{ thread, mem, io }} {{
            let a = thread.spawn(twice, 4);
            let b = thread.spawn(twice, 5);
            let c = thread.spawn(add, Job {{ a: 100, b: 1 }});
            let own d: Thread@Running = thread.spawn(small, 200);
            io.println(thread.join(a));
            io.println(thread.join(b));
            io.println(thread.join(c));
            ret thread.join(d);
        }}"
    );
    let m = verified(&src);
    let mut names: Vec<&str> = m
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .filter(|n| n.starts_with("thread$"))
        .collect();
    names.sort_unstable();
    assert_eq!(names, ["thread$add", "thread$small", "thread$twice"]);
    assert_eq!(kinds(&m, "thread$add"), [IntrinsicKind::MemFree]);
    assert!(insts(&m, "main")
        .iter()
        .any(|i| matches!(i, Inst::FuncAddr { func, .. } if *func == m.fn_index["thread$twice"])));
    let (r, t) = run(&src);
    assert_eq!((r, t), (200, vec![8, 10, 101]));
}

#[test]
fn a_moved_thread_argument_is_dropped_once_by_the_thread() {
    let (_, t) = run(&format!(
        "{TRACED}
        fn eat(own t: T) -> i64 eff {{ io }} {{ io.println(50); ret t.id; }}
        fn main() -> i64 eff {{ thread, mem, io }} {{
            let v = T {{ id: 3 }};
            let h = thread.spawn(eat, v);
            io.println(thread.join(h));
            ret 0;
        }}"
    ));
    assert_eq!(t, [50, 3, 3]);
}

#[test]
fn spawning_a_diverging_worker_requires_a_diverging_caller() {
    let source = "fn work(n: i64) -> i64 eff { diverge } { ret n; }
        fn main() -> i64 eff { thread, mem, diverge } {
            let h = thread.spawn(work, 42);
            ret thread.join(h);
        }";
    assert_eq!(run(source).0, 42);
    let denied = lower_err(&source.replace("mem, diverge", "mem"));
    assert!(
        denied.contains("requires the caller to declare `diverge`"),
        "{denied}"
    );
}

#[test]
fn unsupported_thread_targets_and_borrows_are_rejected() {
    for (f, stmt, code) in [
        (
            "fn w(a: i64, b: i64) -> i64 { ret a; }",
            "thread.spawn(w, 1)",
            "E_THREAD_TARGET",
        ),
        ("fn w(a: i64) { }", "thread.spawn(w, 1)", "E_THREAD_TARGET"),
        (
            "fn w(view a: i64) -> i64 { ret a; }",
            "thread.spawn(w, 1)",
            "E_THREAD_TARGET",
        ),
        (
            "fn w(a: i64) -> i64 eff { diverge } { ret a; }",
            "thread.spawn(w, 1)",
            "E_THREAD_TARGET",
        ),
        (
            "fn w(own a: Slice<u8>) -> i64 { ret 0; }",
            "thread.spawn(w, \"x\")",
            "E_THREAD_BORROW",
        ),
    ] {
        let e = lower_err(&format!(
            "{f} fn main() -> i64 {{ let h = {stmt}; ret thread.join(h); }}"
        ));
        assert!(e.contains(code), "{f}: {e}");
    }
    let e = lower_err(
        "fn w(a: i64) -> i64 { ret a; }
         fn go(view n: i64) -> i64 { let h = thread.spawn(w, n); ret thread.join(h); }
         fn main() -> i64 { ret go(1); }",
    );
    assert!(e.contains("E_THREAD_BORROW"), "{e}");
}

#[test]
fn trap_and_exit_end_the_block_without_drops() {
    let src = format!(
        "{TRACED}
        fn die(x: i64) -> i64 eff {{ os, io }} {{
            let v = T {{ id: 1 }};
            if x > 0 {{ os.exit(x); io.println(8); }}
            let y: i64 = match x {{ 0 => rt.trap(), _ => 2 }};
            ret y;
        }}
        fn main() -> i64 eff {{ os, io }} {{ ret die(0 - 1); }}"
    );
    let m = verified(&src);
    let die = &m.functions[m.fn_index["die"].0 as usize];
    for kind in [IntrinsicKind::OsExit, IntrinsicKind::Trap] {
        let block = die
            .blocks
            .iter()
            .find(|b| {
                b.insts
                    .iter()
                    .any(|i| matches!(i, Inst::Intrinsic { kind: k, .. } if *k == kind))
            })
            .expect("diverging block");
        assert!(
            matches!(block.term, Terminator::Unreachable),
            "{}",
            format_module(&m)
        );
        assert!(
            matches!(block.insts.last(), Some(Inst::Intrinsic { kind: k, .. }) if *k == kind),
            "{}",
            format_module(&m)
        );
    }
    assert_eq!(run(&src), (2, vec![1]));
}

#[test]
fn trap_aborts_and_exit_returns_its_code() {
    let trap = verified("fn main() -> i64 { rt.trap(); }");
    assert!(interpret_entry(&trap).is_err());
    let src = "fn main() -> i64 eff { os, io } { io.println(1); os.exit(7); ret 0; }";
    assert_eq!(run(src), (7, vec![1]));
}

#[test]
fn environment_and_syscall_intrinsics_have_the_contract_shapes() {
    let m = verified(
        r#"fn main() -> i64 eff { os, raw_mem, mem } {
            let n = os.env_len("HOME");
            let v = os.env("HOME");
            let r = os.syscall6(39, 0, 0, 0, 0, 0, 0);
            ret n + slice.len(v) + r;
        }"#,
    );
    assert_eq!(
        kinds(&m, "main"),
        [
            IntrinsicKind::OsEnvLen,
            IntrinsicKind::OsEnv,
            IntrinsicKind::OsSyscall6
        ]
    );
}

#[test]
fn selfhost_bootstrap_lowers() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../selfhost/wordc_bootstrap.word"
    );
    let src = std::fs::read_to_string(path).expect("read bootstrap");
    let m = verified(&src);
    assert!(m.uses_intrinsic(IntrinsicKind::OsSyscall6));
}

#[test]
fn borrowing_a_droppable_through_a_projection_does_not_drop_it() {
    let (_, t) = run(&format!(
        "{TRACED}
        struct W {{ t: T }}
        fn get(view w: W) -> view T {{ ret w.t; }}
        fn peek(view t: T) -> i64 {{ ret t.id; }}
        fn at(p: i64) -> view T eff {{ mem, raw_mem }} {{ ret mem.place::<T>(p, 0); }}
        fn main() -> i64 eff {{ mem, raw_mem, io }} {{
            let w = W {{ t: T {{ id: 4 }} }};
            io.println(peek(get(w)));
            io.println(get(w).id);
            let p = mem.alloc(16);
            mem.put::<T>(p, 0, T {{ id: 6 }});
            io.println(peek(at(p)));
            io.println(at(p).id);
            let x = mem.take::<T>(p, 0);
            mem.free(p, 16);
            ret 0;
        }}"
    ));
    assert_eq!(t, [4, 4, 6, 6, 6, 4]);
}

#[test]
fn a_diverging_arm_of_an_aggregate_match_has_no_value() {
    let (r, _) = run("struct P { a: i64, b: i64 }
         fn pick(k: i64) -> P {
             let p: P = match k { 0 => rt.trap(), _ => P { a: k, b: 2 } };
             ret p;
         }
         fn main() -> i64 { let p = pick(40); ret p.a + p.b; }");
    assert_eq!(r, 42);
}

#[test]
fn m2a_methods_try_if_match_contextual_variants_execute() {
    let (r, _) = run(r#"
        enum Result<T, E> {
            Ok(T),
            Err(E),
        }

        opaque struct Counter {
            n: i64,
        }
        model val: i64 = n
        inv val >= 0

        impl Counter {
            pub fn new() -> Self
                ens ret.val == 0
            {
                ret Self { n: 0 };
            }

            pub fn add(inout self, d: i64)
                req d >= 0 && d <= 100 && self.val <= 1000
                ens self.val == old(self.val) + d
            {
                self.n = self.n + d;
            }

            pub fn get(view self) -> i64
                ens ret == self.val
            {
                ret self.n;
            }
        }

        fn checked_div(a: i64, b: i64) -> Result<i64, i64>
            req a >= 0 && a <= 1000
        {
            if b <= 0 {
                ret .Err(-1);
            }
            ret .Ok(a / b);
        }

        fn pipeline(x: i64, y: i64) -> Result<i64, i64> {
            let a = checked_div(100, x)?;
            if a < 0 || a > 1000 { ret .Err(-2); }
            let b = checked_div(a, y)?;
            if b > 1000 { ret .Err(-3); }
            ret .Ok(b + 2);
        }

        fn main() -> i64 {
            let c = Counter::new();
            c.add(5);
            let ok_val: i64 = match pipeline(c.get(), 2) {
                .Ok(v) => v,
                .Err(e) => e,
            };
            let err_val: i64 = match pipeline(c.get(), 0) {
                .Ok(v) => v,
                .Err(e) => e,
            };
            let bonus: i64 = if ok_val == 12 && err_val == -1 { 30 } else { 0 };
            ret ok_val + bonus;
        }
        "#);
    assert_eq!(r, 42);
}

#[test]
fn m2b_iface_generic_dispatch_executes_statically() {
    let (r, _) = run(r#"
        pub iface Ord {
            fn cmp(view self, view other: Self) -> i64
                ens ret >= -1 && ret <= 1;
        }

        struct Score {
            v: i64,
        }

        impl Ord for i64 {
            fn cmp(view self, view other: i64) -> i64
                ens ret >= -1 && ret <= 1
            {
                if self < other { ret -1; }
                if self > other { ret 1; }
                ret 0;
            }
        }

        impl Ord for Score {
            fn cmp(view self, view other: Score) -> i64
                ens ret >= -1 && ret <= 1
            {
                if self.v < other.v { ret -1; }
                if self.v > other.v { ret 1; }
                ret 0;
            }
        }

        pub fn pick_min<T: Ord>(own a: T, own b: T) -> T {
            if a.cmp(b) <= 0 {
                ret a;
            }
            ret b;
        }

        fn main() -> i64 {
            let x = pick_min(40, 30);
            let s = pick_min(Score { v: 12 }, Score { v: 99 });
            if x >= 0 && x <= 100 && s.v >= 0 && s.v <= 100 {
                ret x + s.v;
            }
            ret 0;
        }
        "#);
    assert_eq!(r, 42);
}

fn check_box_drops(source: &str, expected: &str) {
    let alloc = r#"
        pub opaque struct Box<T> { ptr: i64 }
        drop Box<T>(self) eff { mem, raw_mem } {
            if self.ptr != 0 {
                if true { let value = mem.take::<T>(self.ptr, 0); }
                mem.free(self.ptr, mem.size_of::<T>());
            }
        }
        fn boxed<T>(own v: T) -> Box<T> eff { mem, raw_mem } {
            let p = mem.alloc(mem.size_of::<T>());
            mem.put::<T>(p, 0, v);
            ret Box { ptr: p };
        }
        struct Trace { id: i64 }
        drop Trace(self) eff { io } { io.println(self.id); }
    "#;
    let mut program = parse(&format!("{alloc}{source}"));
    program.structs[0].crate_name = "std-alloc".into();
    program.drops[0].crate_name = "std-alloc".into();
    for compile in [lower_program, compile_to_ir] {
        let module = compile(&program, LowerOptions::default()).unwrap();
        verify_module(&module).unwrap();
        let result = interpret_entry(&module).unwrap();
        assert_eq!(result.live_heap_blocks, 0);
        assert_eq!(result.stdout, expected.as_bytes());
    }
}

#[test]
fn single_box_links_drop_in_order_without_recursing_or_leaking() {
    let expected: String = (0..=600)
        .rev()
        .chain((0..=600).map(|i| -i))
        .map(|i| format!("{i}\n"))
        .collect();
    check_box_drops(
        r#"
        enum List { Nil, Cons(i64, Box<List>) }
        enum Option<T> { Some(T), None }
        struct Node { first: Trace, next: Option<Box<Node>>, last: Trace }
        fn main() -> i64 eff { mem, raw_mem, io } {
            let list: List = List::Nil;
            let node = Node { first: Trace { id: 0 }, next: Option::None, last: Trace { id: 0 } };
            let i = 1;
            while i <= 600 {
                list = List::Cons(i, boxed(list));
                node = Node { first: Trace { id: i }, next: Option::Some(boxed(node)), last: Trace { id: -i } };
                i = i + 1;
            }
            ret 0;
        }
    "#,
        &expected,
    );
}

#[test]
fn an_empty_box_link_finishes_both_nodes_in_order() {
    check_box_drops(
        r#"
        enum Chain { End, Next(Trace, Box<Chain>, Trace) }
        fn empty<T>() -> Box<T> { ret Box { ptr: 0 }; }
        fn main() -> i64 eff { mem, raw_mem, io } {
            let tail = Chain::Next(Trace { id: 2 }, empty::<Chain>(), Trace { id: 3 });
            let chain = Chain::Next(Trace { id: 1 }, boxed(tail), Trace { id: 4 });
            ret 0;
        }
    "#,
        "1\n2\n3\n4\n",
    );
}

#[test]
fn branching_boxes_and_declared_drops_keep_their_cleanup() {
    check_box_drops(
        r#"
        enum Tree { Leaf(Trace), Fork(Box<Tree>, Box<Tree>) }
        enum Custom { End, Next(Box<Custom>) }
        drop Custom(self) eff { io } { io.println(7); }
        enum Chain { Stop(Trace), Next(Trace, Box<Chain>, Trace) }
        fn main() -> i64 eff { mem, raw_mem, io } {
            let tree = Tree::Fork(boxed(Tree::Leaf(Trace { id: 1 })), boxed(Tree::Leaf(Trace { id: 2 })));
            let custom = Custom::Next(boxed(Custom::End));
            let chain = Chain::Next(Trace { id: 3 }, boxed(Chain::Stop(Trace { id: 4 })), Trace { id: 5 });
            ret 0;
        }
    "#,
        "3\n4\n5\n7\n7\n1\n2\n",
    );
}

#[test]
fn scoped_scalar_and_aggregate_aliases_write_original_memory() {
    let src = format!(
        r#"{HOLDER}
        fn pair(p: i64) -> inout P eff {{ mem, raw_mem }} {{ ret mem.place::<P>(p, 0); }}
        fn main() -> i64 eff {{ mem, raw_mem }} {{
            let p = mem.alloc(16);
            mem.put::<P>(p, 0, P {{ a: 20, b: 19 }});
            if true {{
                let inout a = elem(p, 0);
                bump(a);
            }}
            if true {{
                let x = pair(p);
                x.b = x.b + 2;
            }}
            let t = mem.take::<P>(p, 0);
            mem.free(p, 16);
            let h = Holder {{ p: t, n: 1, s: "" }};
            let q = first(h);
            ret q.a + q.b;
        }}"#
    );
    assert_eq!(run(&src).0, 42);
}

#[test]
fn match_inout_binds_scalar_and_tuple_payloads_in_place() {
    let src = "struct P { x: i64 }
        enum E { One(i64), Pair(P, i64), Empty }
        fn edit(inout e: E) {
            match inout e {
                E::One(x) => { x = x + 1; }
                E::Pair(p, y) => { p.x = p.x + 2; y = y + 3; }
                E::Empty => { e = E::One(1); }
            }
        }
        fn read(view e: E) -> i64 {
            match e {
                E::One(x) => { ret x; }
                E::Pair(p, y) => { ret p.x + y; }
                E::Empty => { ret 0; }
            }
        }
        fn main() -> i64 {
            let a = E::Empty;
            edit(a);
            edit(a);
            let b = E::Pair(P { x: 30 }, 5);
            edit(b);
            ret read(a) + read(b);
        }";
    assert_eq!(run(src).0, 42);
}

#[test]
fn nested_assignment_and_borrow_evaluate_each_index_once() {
    let src = "struct Row { xs: [i64; 2] }
        struct Grid { rows: [Row; 2] }
        fn idx(inout calls: i64) -> i64 { calls = calls + 1; ret 1; }
        fn main() -> i64 {
            let g = Grid { rows: [Row { xs: [1, 2] }, Row { xs: [3, 4] }] };
            let n = 0;
            g.rows[idx(n)].xs[0] = 40;
            if true {
                let inout x = g.rows[1].xs[0];
                x = x + 1;
            }
            ret g.rows[1].xs[0] + n;
        }";
    assert_eq!(run(src).0, 42);
}

#[test]
fn wide_bits_round_trip_through_read_only_arrays() {
    let src = "const MAX: u64 = 18446744073709551615;
        const WORDS: [u64; 3] = [0, 9223372036854775808, MAX];
        fn at(view xs: [u64; 3], i: i64) -> u64 { ret xs[i]; }
        fn main() -> i64 {
            let hi = bits_i64_to_u64(-9223372036854775808);
            let top = bits_u64_to_i64(at(WORDS, 2));
            if hi == WORDS[1] && 18446744073709551615 > hi { ret top + 43; }
            ret 0;
        }";
    assert_eq!(run(src).0, 42);
    let m = verified(src);
    assert_eq!(m.strings.len(), 1);
    assert_eq!(&m.strings[0].as_bytes()[16..], &[255; 8]);
    assert!(m.used_intrinsics.is_empty());
    assert!(!insts(&m, "main")
        .iter()
        .any(|i| matches!(i, Inst::MemCopy { .. })));
}

#[test]
fn slice_field_keeps_the_borrowed_range() {
    let src = r#"struct Lexer { src: view Slice<u8>, pos: i64 }
        fn next(inout lex: Lexer) -> i64 {
            let b = lex.src[lex.pos];
            lex.pos = lex.pos + 1;
            ret b;
        }
        fn main() -> i64 {
            let text = "x*y";
            let lex = Lexer { src: slice.subslice(text, 1, 2), pos: 0 };
            ret next(lex);
        }"#;
    assert_eq!(run(src).0, 42);
}

#[test]
fn scoped_aliases_and_named_lookup_tables() {
    let src = "const N: i64 = 4;
        const LUT: [i64; N] = [9, 11, 13, 17];
        struct P { x: i64 }
        fn main() -> i64 {
            let total = 0;
            for i in 0..4 {
                let inout n = total;
                n = wrapping_add(n, LUT[i]);
            }
            let p = P { x: total };
            if true {
                let inout x = p.x;
                x = x - 8;
            }
            ret p.x;
        }";
    assert_eq!(run(src).0, 42);
}

#[test]
fn in_place_box_tree_retains_owners_and_releases_every_node() {
    check_box_drops(
        r#"
        enum Option<T> { Some(T), None }
        struct Node { key: Trace, left: Option<Box<Node>>, right: Option<Box<Node>> }
        fn box_at_mut<T>(inout b: Box<T>) -> inout T eff { mem, raw_mem } {
            ret mem.place::<T>(b.ptr, 0);
        }
        fn insert(inout root: Option<Box<Node>>, key: i64) eff { mem, raw_mem, io } {
            match inout root {
                Option::Some(b) => {
                    let node = box_at_mut(b);
                    if key < node.key.id { insert(node.left, key); }
                    else { insert(node.right, key); }
                }
                Option::None => {
                    root = Option::Some(boxed(Node {
                        key: Trace { id: key }, left: Option::None, right: Option::None
                    }));
                }
            }
        }
        fn main() -> i64 eff { mem, raw_mem, io } {
            let tree: Option<Box<Node>> = Option::None;
            insert(tree, 8);
            insert(tree, 4);
            insert(tree, 12);
            insert(tree, 2);
            io.println(99);
            ret 0;
        }
        "#,
        "99\n8\n4\n2\n12\n",
    );
}

#[test]
fn field_projections_preserve_parameter_origin_and_mutability() {
    let src = "struct P { x: i64, y: i64 }
        fn read(view p: P) -> view i64 { let view y = p.y; ret y; }
        fn write(inout p: P) -> inout i64 { ret p.y; }
        fn main() -> i64 {
            let p = P { x: 0, y: 1 };
            if true { let a = write(p); a = 42; }
            let b = read(p);
            ret b;
        }";
    assert_eq!(run(src).0, 42);
    let constrained = "struct P { x: i64{0..9} }
        pub fn bad(inout p: P) -> inout i64 { ret p.x; }";
    assert!(lower_err(constrained).contains("E_STACK_ESCAPE"));
    let mismatched = "struct P { x: i64 }
        pub fn bad(inout p: P) -> inout u64 { ret p.x; }";
    assert!(lower_err(mismatched).contains("E_TYPE_MISMATCH"));
}

#[test]
fn borrowed_bytes_keep_their_width_and_read_only_origin() {
    let source = "fn main() -> i64 {
        let a: [u8; 3] = [10, 11, 12];
        if true {
            let inout b = a[1];
            b = 20;
        }
        let view x = a[0];
        ret x + a[1] + a[2];
    }";
    assert_eq!(run(source).0, 42);
    let bad = "fn main() -> i64 {
        let a = [1, 2];
        let view xs = a;
        xs[0] = 4;
        ret 0;
    }";
    assert!(lower_err(bad).contains("E_VIEW_MUTATE"));
}

#[test]
fn array_constants_copy_into_writable_values() {
    let src = "const LUT: [i64; 2] = [1, 2];
        fn update(own a: [i64; 2]) -> i64 { a[0] = 41; ret a[0]; }
        fn main() -> i64 { ret update(LUT) + LUT[0]; }";
    assert_eq!(run(src).0, 42);
}

#[test]
fn thread_wait_reuses_the_joined_value_until_consumption() {
    let source = "fn id(v: i64) -> i64 { ret v; }
        fn main() -> i64 eff { thread, mem, io } {
            let h = thread.spawn(id, -1234567890123);
            io.println(thread.wait(h));
            io.println(thread.wait(h));
            ret thread.join(h);
        }";
    let value = -1234567890123;
    assert_eq!(run(source), (value, vec![value, value]));
    assert_eq!(
        interpret_entry(&verified(source)).unwrap().live_heap_blocks,
        0
    );
}
