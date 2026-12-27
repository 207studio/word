pub mod cfg;
pub mod debug;
pub mod fmt;
pub mod ir;
pub mod layout;
pub mod live;
pub mod regalloc;
pub mod reloc;
pub mod simd;
pub mod stdio;
pub mod verify;

pub use fmt::format_module;
pub use ir::{
    canonical_int, eval_cast, BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrExtern,
    IrFunc, IrLiteral, IrModule, IrParam, IrRetTy, IrType, IrUnOp, MemWidth, SlotId, StackSlot,
    StrId, Terminator, ValueId,
};
pub use layout::{
    align_up_i32, build_enum_map, build_scalar_enum_map, eval_checked_const_i64,
    eval_program_consts, flatten_field_access, ir_type_of, is_numeric_literal, join_element_types,
    mem_width_of, validate_program_ast, ConstEnv, EnumLayout, StructLayout, TypeLayouts,
};
pub use verify::verify_module;

#[cfg(test)]
mod analysis_tests;
