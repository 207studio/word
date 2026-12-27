use word_ir::{IrBinOp, IrType, IrUnOp};

use crate::{emit_i64_const, emit_local_get};

pub(crate) fn emit_float_from_bits(out: &mut Vec<u8>, ty: IrType) {
    if ty == IrType::F32 {
        out.extend_from_slice(&[0xa7, 0xbe]);
    } else {
        out.push(0xbf);
    }
}

pub(crate) fn emit_float_to_bits(out: &mut Vec<u8>, ty: IrType) {
    if ty == IrType::F32 {
        out.extend_from_slice(&[0xbc, 0xad]);
    } else {
        out.push(0xbd);
    }
}

pub(crate) fn emit_canonicalise(out: &mut Vec<u8>, ty: IrType) {
    let mask = match ty {
        IrType::Bool => 1,
        IrType::U8 => 0xff,
        IrType::U16 => 0xffff,
        IrType::U32 => 0xffff_ffff,
        IrType::I8 => return out.push(0xc2),
        IrType::I16 => return out.push(0xc3),
        IrType::I32 => return out.push(0xc4),
        _ => return,
    };
    emit_i64_const(out, mask);
    out.push(0x83);
}

fn emit_float_const(out: &mut Vec<u8>, ty: IrType, v: f64) {
    if ty == IrType::F32 {
        out.push(0x43);
        out.extend_from_slice(&(v as f32).to_le_bytes());
    } else {
        out.push(0x44);
        out.extend_from_slice(&v.to_le_bytes());
    }
}

pub(crate) fn emit_cast(out: &mut Vec<u8>, src: u32, from: IrType, to: IrType) {
    emit_local_get(out, src);
    if !from.is_float() {
        if to.is_float() {
            out.push(match (to, from.is_unsigned64()) {
                (IrType::F32, false) => 0xb4,
                (IrType::F32, true) => 0xb5,
                (_, false) => 0xb9,
                (_, true) => 0xba,
            });
            emit_float_to_bits(out, to);
        } else {
            emit_canonicalise(out, to);
        }
        return;
    }

    emit_float_from_bits(out, from);
    let single = from == IrType::F32;
    if to.is_float() {
        if from != to {
            out.push(if single { 0xbb } else { 0xb6 });
        }
        emit_float_to_bits(out, to);
        return;
    }

    let trunc_i32_s = if single { 0x00 } else { 0x02 };
    match to {
        IrType::Bool => {
            emit_float_const(out, from, 0.0);
            out.extend_from_slice(&[if single { 0x5c } else { 0x62 }, 0xad]);
        }
        IrType::I8 | IrType::I16 | IrType::U8 | IrType::U16 => {
            let (lo, hi) = match to {
                IrType::I8 => (f64::from(i8::MIN), f64::from(i8::MAX)),
                IrType::I16 => (f64::from(i16::MIN), f64::from(i16::MAX)),
                IrType::U8 => (0.0, f64::from(u8::MAX)),
                _ => (0.0, f64::from(u16::MAX)),
            };
            emit_float_const(out, from, lo);
            out.push(if single { 0x97 } else { 0xa5 });
            emit_float_const(out, from, hi);
            out.push(if single { 0x96 } else { 0xa4 });
            out.extend_from_slice(&[0xfc, trunc_i32_s, 0xac]);
        }
        IrType::I32 => out.extend_from_slice(&[0xfc, trunc_i32_s, 0xac]),
        IrType::U32 => out.extend_from_slice(&[0xfc, trunc_i32_s + 1, 0xad]),
        IrType::U64 | IrType::Usize | IrType::Ptr => {
            out.extend_from_slice(&[0xfc, if single { 0x05 } else { 0x07 }]);
        }
        _ => out.extend_from_slice(&[0xfc, if single { 0x04 } else { 0x06 }]),
    }
}

pub(crate) fn emit_binop(
    out: &mut Vec<u8>,
    op: IrBinOp,
    ty: IrType,
    l: u32,
    r: u32,
) -> Result<(), String> {
    if op.is_float() != ty.is_float() {
        return Err(format!("wasm: operator {:?} on operand type {:?}", op, ty));
    }
    if op.is_float() {
        return emit_float_binop(out, op, ty, l, r);
    }
    let pick = |signed: u8, unsigned: u8| {
        if ty.is_unsigned64() {
            unsigned
        } else {
            signed
        }
    };
    let get_both = |out: &mut Vec<u8>| {
        emit_local_get(out, l);
        emit_local_get(out, r);
    };
    match op {
        IrBinOp::Min | IrBinOp::Max => {
            get_both(out);
            get_both(out);
            out.push(if op == IrBinOp::Min {
                pick(0x53, 0x54)
            } else {
                pick(0x55, 0x56)
            });
            out.push(0x1b);
            return Ok(());
        }
        IrBinOp::SatSub => {
            if ty.is_unsigned64() {
                get_both(out);
                out.push(0x7d);
            } else {
                emit_i64_const(out, i64::MAX);
                get_both(out);
                out.push(0x7d);
                get_both(out);
                out.push(0x7d);
                emit_i64_const(out, 0);
                out.extend_from_slice(&[0x53, 0x1b]);
            }
            emit_i64_const(out, 0);
            get_both(out);
            out.extend_from_slice(&[pick(0x55, 0x56), 0x1b]);
            return Ok(());
        }
        _ => {}
    }
    get_both(out);
    let (code, is_compare) = match op {
        IrBinOp::Add | IrBinOp::WrappingAdd => (0x7c, false),
        IrBinOp::Sub | IrBinOp::WrappingSub => (0x7d, false),
        IrBinOp::Mul | IrBinOp::WrappingMul => (0x7e, false),
        IrBinOp::Div => (pick(0x7f, 0x80), false),
        IrBinOp::Mod => (pick(0x81, 0x82), false),
        IrBinOp::BitAnd => (0x83, false),
        IrBinOp::BitOr => (0x84, false),
        IrBinOp::BitXor => (0x85, false),
        IrBinOp::Shl => (0x86, false),
        IrBinOp::Shr => (if ty.is_signed() { 0x87 } else { 0x88 }, false),
        IrBinOp::Eq => (0x51, true),
        IrBinOp::Ne => (0x52, true),
        IrBinOp::Lt => (pick(0x53, 0x54), true),
        IrBinOp::Gt => (pick(0x55, 0x56), true),
        IrBinOp::Le => (pick(0x57, 0x58), true),
        IrBinOp::Ge => (pick(0x59, 0x5a), true),
        _ => return Err(format!("wasm: unsupported integer operator {:?}", op)),
    };
    out.push(code);
    if is_compare {
        out.push(0xad);
    }
    Ok(())
}

fn emit_float_binop(
    out: &mut Vec<u8>,
    op: IrBinOp,
    ty: IrType,
    l: u32,
    r: u32,
) -> Result<(), String> {
    let (single, double, is_compare) = match op {
        IrBinOp::FAdd => (0x92, 0xa0, false),
        IrBinOp::FSub => (0x93, 0xa1, false),
        IrBinOp::FMul => (0x94, 0xa2, false),
        IrBinOp::FDiv => (0x95, 0xa3, false),
        IrBinOp::FEq => (0x5b, 0x61, true),
        IrBinOp::FNe => (0x5c, 0x62, true),
        IrBinOp::FLt => (0x5d, 0x63, true),
        IrBinOp::FGt => (0x5e, 0x64, true),
        IrBinOp::FLe => (0x5f, 0x65, true),
        IrBinOp::FGe => (0x60, 0x66, true),
        _ => return Err(format!("wasm: unsupported float operator {:?}", op)),
    };
    emit_local_get(out, l);
    emit_float_from_bits(out, ty);
    emit_local_get(out, r);
    emit_float_from_bits(out, ty);
    out.push(if ty == IrType::F32 { single } else { double });
    if is_compare {
        out.push(0xad);
    } else {
        emit_float_to_bits(out, ty);
    }
    Ok(())
}

pub(crate) fn emit_unop(out: &mut Vec<u8>, op: IrUnOp, ty: IrType, v: u32) -> Result<(), String> {
    if !op.accepts(ty) {
        return Err(format!("wasm: operator {:?} on operand type {:?}", op, ty));
    }
    match op {
        IrUnOp::Neg => {
            emit_i64_const(out, 0);
            emit_local_get(out, v);
            out.push(0x7d);
        }
        IrUnOp::Not => {
            emit_local_get(out, v);
            out.extend_from_slice(&[0x50, 0xad]);
        }
        IrUnOp::Clz | IrUnOp::Ctz | IrUnOp::Popcount => {
            emit_local_get(out, v);
            out.push(match op {
                IrUnOp::Clz => 0x79,
                IrUnOp::Ctz => 0x7a,
                _ => 0x7b,
            });
        }
        IrUnOp::FNeg | IrUnOp::SqrtF64 => {
            emit_local_get(out, v);
            emit_float_from_bits(out, ty);
            out.push(match (op, ty) {
                (IrUnOp::SqrtF64, _) => 0x9f,
                (_, IrType::F32) => 0x8c,
                _ => 0x9a,
            });
            emit_float_to_bits(out, ty);
        }
    }
    Ok(())
}
