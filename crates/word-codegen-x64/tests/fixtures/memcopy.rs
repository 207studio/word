use std::fmt::Write;
use word_ir::{Inst, IntrinsicKind, IrModule};
use word_ir_lower::{compile_to_ir_with_opt, LowerOptions, OptLevel};

pub fn module() -> IrModule {
    let mut src = String::from(
        "fn fill(p: i64, n: i64) eff { mem, raw_mem } {
            let i = 0;
            while i < n { mem.store_u8(p, i, i & 255); i = i + 1; }
        }
        fn check(p: i64, d: i64, s: i64, n: i64) -> i64 eff { mem, raw_mem } {
            let i = 0;
            while i < n + 20 {
                let j = i;
                if i >= d && i < d + n { j = i - d + s; }
                if mem.load_u8(p, i) != (j & 255) { ret 1; }
                i = i + 1;
            }
            ret 0;
        }
        fn run(p: i64, d: i64, s: i64) -> i64 eff { mem, raw_mem } {",
    );
    let sizes = [
        0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 48, 63, 64, 65, 79, 80, 4099,
    ];
    for n in sizes {
        writeln!(
            src,
            "fill(p, {}); mem.move_bytes(p, d, p, s, {n});
            if check(p, d, s, {n}) != 0 {{ ret 1; }}",
            n + 20
        )
        .unwrap();
    }
    src.push_str(
        "ret 0; }
        fn main() -> i64 eff { mem, raw_mem } {
            let p = mem.alloc(4120);
            let errors = run(p, 1, 2) + run(p, 2, 1) + run(p, 3, 3)
                + run(p, 1, 18) + run(p, 18, 1);
            mem.free(p, 4120);
            ret errors;
        }",
    );
    let mut module =
        compile_to_ir_with_opt(&super::parse(&src), LowerOptions::default(), OptLevel::Fast)
            .unwrap();
    let mut sizes = sizes.into_iter();
    for inst in module
        .functions
        .iter_mut()
        .flat_map(|f| &mut f.blocks)
        .flat_map(|b| &mut b.insts)
    {
        if let Inst::Intrinsic {
            kind: IntrinsicKind::MemMove,
            args,
            ..
        } = inst
        {
            *inst = Inst::MemCopy {
                dst: args[0],
                src: args[1],
                size: sizes.next().unwrap(),
            };
        }
    }
    assert_eq!(sizes.len(), 0);
    module.used_intrinsics.remove(&IntrinsicKind::MemMove);
    module
}
