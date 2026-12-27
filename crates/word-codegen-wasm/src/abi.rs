use word_ast::ast::{Ownership, Program, Type};
use word_c_abi::pal::PalSchemaV1 as Pal;
use word_ir::{align_up_i32, IrFunc, IrParam, IrRetTy, IrType};

use crate::num::{emit_canonicalise, emit_float_from_bits, emit_float_to_bits};
use crate::{emit_i32_const, emit_i64_const, emit_local_get, emit_local_set, write_uleb, Body};

pub(crate) const VAL_I32: u8 = 0x7f;
pub(crate) const VAL_I64: u8 = 0x7e;
pub(crate) const VAL_F32: u8 = 0x7d;
pub(crate) const VAL_F64: u8 = 0x7c;

fn invalid_pal() -> String {
    format!(
        "wasm: E_FFI_TYPE: expected pub extern \"C\" fn {}(inout page: [i64; {}]) -> i64",
        Pal::ENTRY,
        Pal::PAGE_WORDS
    )
}

pub(crate) fn validate_pal_source(program: &Program) -> Result<(), String> {
    for f in &program.functions {
        if !f.is_extern_c || f.name.rsplit("::").next() != Some(Pal::ENTRY) {
            continue;
        }
        if !f.is_pub
            || f.is_proof()
            || !f.type_params.is_empty()
            || f.ret_ty != Type::I64
            || !f.requires.is_empty()
            || !matches!(f.params.as_slice(), [p] if p.ownership == Ownership::Inout
                && matches!(&p.ty, Type::Array(ty, len) if **ty == Type::I64 && *len == Pal::PAGE_WORDS as usize))
        {
            return Err(invalid_pal());
        }
    }
    Ok(())
}

pub(crate) fn reserve_pal(
    functions: &[IrFunc],
    data_end: i32,
) -> Result<(Option<i32>, i32), String> {
    let Some(f) = functions
        .iter()
        .find(|f| f.export_name.as_deref() == Some(Pal::ENTRY))
    else {
        return Ok((None, data_end));
    };
    if !f.is_extern_c
        || !f.is_pub
        || f.ret_ty != IrRetTy::Scalar(IrType::I64)
        || !matches!(f.params.as_slice(), [IrParam::AggPtr { size, .. }] if i64::from(*size) == Pal::PAGE_BYTES)
    {
        return Err(invalid_pal());
    }
    let base = align_up_i32(data_end, Pal::WORD_BYTES as i32)?;
    let end = base
        .checked_add(Pal::PAGE_BYTES as i32)
        .ok_or_else(|| "wasm: PAL page address overflow".to_string())?;
    Ok((Some(base), end))
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Sig {
    pub(crate) params: Vec<u8>,
    pub(crate) results: Vec<u8>,
}

fn c_valtype(ty: IrType) -> Result<u8, String> {
    match ty {
        IrType::I64 | IrType::U64 => Ok(VAL_I64),
        IrType::F32 => Ok(VAL_F32),
        IrType::F64 => Ok(VAL_F64),
        IrType::I8
        | IrType::I16
        | IrType::I32
        | IrType::U8
        | IrType::U16
        | IrType::U32
        | IrType::Usize
        | IrType::Bool
        | IrType::Ptr => Ok(VAL_I32),
        IrType::Unit => Err("wasm: unit is not a C ABI value type".to_string()),
    }
}

pub(crate) fn c_sig(args: &[IrType], ret: IrType) -> Result<Sig, String> {
    let params = args
        .iter()
        .map(|&t| c_valtype(t))
        .collect::<Result<Vec<_>, _>>()?;
    let results = if ret == IrType::Unit {
        Vec::new()
    } else {
        vec![c_valtype(ret)?]
    };
    Ok(Sig { params, results })
}

pub(crate) fn push_c_value(out: &mut Vec<u8>, local: u32, ty: IrType) -> Result<(), String> {
    if ty == IrType::Usize {
        emit_local_get(out, local);
        emit_i64_const(out, i64::from(u32::MAX));
        out.extend_from_slice(&[0x56, 0x04, 0x40, 0x00, 0x0b]);
    }
    emit_local_get(out, local);
    match c_valtype(ty)? {
        VAL_I32 => out.push(0xa7),
        VAL_F32 | VAL_F64 => emit_float_from_bits(out, ty),
        _ => {}
    }
    Ok(())
}

pub(crate) fn emit_from_c(out: &mut Vec<u8>, ty: IrType) -> Result<(), String> {
    match ty {
        IrType::Bool => {
            emit_i32_const(out, 0);
            out.extend_from_slice(&[0x47, 0xad]);
        }
        IrType::I8 | IrType::I16 | IrType::I32 => {
            out.push(0xac);
            emit_canonicalise(out, ty);
        }
        IrType::U8 | IrType::U16 | IrType::U32 | IrType::Usize | IrType::Ptr => {
            out.push(0xad);
            emit_canonicalise(out, ty);
        }
        IrType::F32 | IrType::F64 => emit_float_to_bits(out, ty),
        IrType::I64 | IrType::U64 => {}
        IrType::Unit => return Err("wasm: unit is not a C ABI value type".to_string()),
    }
    Ok(())
}

fn export_param_types(func: &IrFunc) -> Vec<IrType> {
    let mut tys = Vec::new();
    for p in &func.params {
        match p {
            IrParam::Scalar { ty, .. } => tys.push(*ty),
            IrParam::Slice { .. } => tys.extend([IrType::Ptr, IrType::Usize]),
            IrParam::AggPtr { .. } => tys.push(IrType::Ptr),
        }
    }
    tys
}

pub(crate) fn export_has_pointer(func: &IrFunc) -> bool {
    export_param_types(func).contains(&IrType::Ptr)
}

pub(crate) fn export_wrapper(func: &IrFunc, target: u32) -> Result<(Sig, Body), String> {
    let params = export_param_types(func);
    let ret = match func.ret_ty {
        IrRetTy::Unit => IrType::Unit,
        IrRetTy::Scalar(ty) => ty,
        IrRetTy::Slice | IrRetTy::SRet(_) => {
            return Err(format!(
                "wasm: E_FFI_TYPE: exported function '{}' must return a scalar or unit",
                func.name
            ))
        }
    };
    let sig = c_sig(&params, ret)?;
    let scratch = params.len() as u32;

    let mut body = Body::default();
    write_uleb(&mut body, 1);
    write_uleb(&mut body, 1);
    body.push(VAL_I64);
    for (i, &ty) in params.iter().enumerate() {
        emit_local_get(&mut body, i as u32);
        emit_from_c(&mut body, ty)?;
    }
    body.call(target);
    if ret == IrType::Unit {
        body.push(0x1a);
    } else {
        emit_local_set(&mut body, scratch);
        push_c_value(&mut body, scratch, ret)?;
    }
    body.push(0x0b);
    Ok((sig, body))
}
