pub mod fmt;
pub mod ir;
pub mod layout;
pub mod verify;

pub use fmt::format_module;
pub use ir::{
    canonical_int, eval_cast, BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrExtern,
    IrFunc, IrModule, IrParam, IrRetTy, IrType, IrUnOp, MemWidth, SlotId, StackSlot, StrId,
    Terminator, ValueId,
};
pub use layout::{
    align_up_i32, build_enum_map, build_scalar_enum_map, eval_checked_const_i64,
    eval_program_consts, flatten_field_access, infer_effective_let_match_type,
    infer_effective_let_type, infer_expr_type_with_env, ir_type_of, is_numeric_literal,
    join_element_types, mem_width_of, resolve_match_arm_binding_type, validate_program_ast, ConstEnv, EnumLayout, StructLayout, TypeLayouts,
};
pub use verify::verify_module;
