use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;

use crate::ir::{canonical_int, eval_cast, IrType, MemWidth};

/// Register type of a value of source type `ty`. Aggregates and slices map to `Ptr`;
/// resources and payload-free enums are `I64`.
pub fn ir_type_of(ty: &Type) -> IrType {
    match ty {
        Type::I8 => IrType::I8,
        Type::I16 => IrType::I16,
        Type::I32 => IrType::I32,
        Type::U8 => IrType::U8,
        Type::U16 => IrType::U16,
        Type::U32 => IrType::U32,
        Type::U64 => IrType::U64,
        Type::Usize => IrType::Usize,
        Type::F32 => IrType::F32,
        Type::F64 => IrType::F64,
        Type::Bool => IrType::Bool,
        Type::Unit => IrType::Unit,
        Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _) | Type::Struct(_) => IrType::Ptr,
        _ => IrType::I64,
    }
}

/// Memory width of a scalar stored as `ty`. `Bool`, `Unit`, resources and
/// payload-free enums occupy an 8-byte slot.
pub fn mem_width_of(ty: &Type) -> MemWidth {
    match ir_type_of(ty) {
        IrType::I8 => MemWidth::I8,
        IrType::I16 => MemWidth::I16,
        IrType::I32 => MemWidth::I32,
        IrType::U8 => MemWidth::U8,
        IrType::U16 => MemWidth::U16,
        IrType::U32 => MemWidth::U32,
        IrType::U64 | IrType::Usize => MemWidth::U64,
        IrType::F32 => MemWidth::F32,
        IrType::F64 => MemWidth::F64,
        _ => MemWidth::I64,
    }
}

fn scalar_size(ty: &Type) -> Option<i32> {
    match ty {
        Type::Struct(_)
        | Type::Enum(_)
        | Type::Slice(_)
        | Type::Array(_, _)
        | Type::NamedArray(_, _)
        | Type::Generic { .. }
        | Type::TypeParam(_)
        | Type::Infer => None,
        _ => Some(mem_width_of(ty).bytes() as i32),
    }
}

/// True for expressions made only of numeric literals, which adapt to their context.
pub fn is_numeric_literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) => true,
        ExprKind::UnOp(UnOp::Neg, x) => is_numeric_literal(x),
        ExprKind::BinOp(op, l, r) => {
            is_arithmetic(*op) && is_numeric_literal(l) && is_numeric_literal(r)
        }
        _ => false,
    }
}

fn is_arithmetic(op: BinOp) -> bool {
    !matches!(
        op,
        BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
    )
}

fn has_float_literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Float(_) => true,
        ExprKind::UnOp(_, x) => has_float_literal(x),
        ExprKind::BinOp(_, l, r) => has_float_literal(l) || has_float_literal(r),
        _ => false,
    }
}

#[derive(Debug, Clone, Default)]
pub struct ConstEnv {
    pub ints: BTreeMap<String, i64>,
    pub bools: BTreeMap<String, bool>,
    pub strs: BTreeMap<String, String>,
    /// Float constants as raw bits in the representation of their declared type.
    pub floats: BTreeMap<String, u64>,
    /// Declared type of every constant.
    pub types: BTreeMap<String, Type>,
}

impl ConstEnv {
    pub fn get_i64(&self, name: &str) -> Option<i64> {
        if let Some(&v) = self.ints.get(name) {
            return Some(v);
        }
        if let Some(&b) = self.bools.get(name) {
            return Some(if b { 1 } else { 0 });
        }
        None
    }

    pub fn get_str(&self, name: &str) -> Option<&str> {
        self.strs.get(name).map(|s| s.as_str())
    }
}

#[derive(Debug, Clone)]
enum ConstVal {
    Int(i64),
    Bool(bool),
    Str(String),
    Float(f64),
}

impl ConstVal {
    fn as_i64(&self) -> Result<i64, String> {
        match self {
            ConstVal::Int(v) => Ok(*v),
            ConstVal::Bool(b) => Ok(if *b { 1 } else { 0 }),
            ConstVal::Str(_) => Err("codegen: cannot use string const as integer".to_string()),
            ConstVal::Float(_) => Err("codegen: cannot use float const as integer".to_string()),
        }
    }

    fn as_f64(&self) -> Result<f64, String> {
        match self {
            ConstVal::Float(f) => Ok(*f),
            ConstVal::Int(v) => Ok(*v as f64),
            _ => Err("codegen: expected a numeric const".to_string()),
        }
    }
}

fn round_to(ty: &Type, f: f64) -> f64 {
    if *ty == Type::F32 {
        f as f32 as f64
    } else {
        f
    }
}

pub fn build_enum_map(program: &Program) -> BTreeMap<String, BTreeMap<String, i64>> {
    let mut enums = BTreeMap::new();
    for e in &program.enums {
        let mut variants = BTreeMap::new();
        for v in &e.variants {
            variants.insert(v.name.clone(), v.discriminant);
        }
        enums.insert(e.name.clone(), variants);
    }
    enums
}

/// Builds a discriminant map containing ONLY scalar (payload-free) enums for safe constant folding.
/// Payload-carrying enums (even unit variants like `Event::Done`) are value-aggregates and MUST NOT
/// be constant-folded to bare `i64` immediates in expression position.
pub fn build_scalar_enum_map(program: &Program) -> BTreeMap<String, BTreeMap<String, i64>> {
    let mut enums = BTreeMap::new();
    for e in &program.enums {
        if e.has_payloads() {
            continue;
        }
        let mut variants = BTreeMap::new();
        for v in &e.variants {
            variants.insert(v.name.clone(), v.discriminant);
        }
        enums.insert(e.name.clone(), variants);
    }
    enums
}

pub fn validate_program_ast(program: &Program) -> Result<(), String> {
    for c in &program.consts {
        validate_type(&c.ty)?;
        validate_expr(&c.value)?;
    }
    for s in &program.structs {
        for (_, fty) in &s.fields {
            validate_type(fty)?;
        }
        for d in s.defaults.iter().flatten() {
            validate_expr(d)?;
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            if let Some(ref pty) = v.payload {
                validate_type(pty)?;
            }
        }
    }
    for f in &program.functions {
        for p in &f.params {
            validate_type(&p.ty)?;
        }
        validate_type(&f.ret_ty)?;
        validate_stmts(&f.body)?;
    }
    for f in &program.extern_fns {
        for p in &f.params {
            validate_type(&p.ty)?;
        }
        validate_type(&f.ret_ty)?;
    }
    for d in &program.drops {
        validate_stmts(&d.body)?;
    }
    Ok(())
}

fn validate_type(ty: &Type) -> Result<(), String> {
    match ty {
        Type::NamedArray(_, name) => Err(format!(
            "codegen: unresolved NamedArray length constant '{}'",
            name
        )),
        Type::Array(elem, _) | Type::Slice(elem) => validate_type(elem),
        Type::Generic { .. } | Type::TypeParam(_) => Err(format!(
            "codegen: generic type '{}' survived monomorphization",
            ty.display()
        )),
        _ => Ok(()),
    }
}

fn validate_stmts(stmts: &[Stmt]) -> Result<(), String> {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                validate_type(ty)?;
                validate_expr(value)?;
            }
            StmtKind::LetMatch {
                ty,
                scrutinee,
                arms,
                ..
            } => {
                validate_type(ty)?;
                validate_expr(scrutinee)?;
                for a in arms {
                    if let Some(p) = &a.pattern {
                        validate_expr(p)?;
                    }
                    validate_stmts(&a.body)?;
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                validate_expr(value)?;
            }
            StmtKind::IndexAssign { index, value, .. } => {
                validate_expr(index)?;
                validate_expr(value)?;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                validate_expr(cond)?;
                validate_stmts(then_body)?;
                validate_stmts(else_body)?;
            }
            StmtKind::Match { scrutinee, arms } => {
                validate_expr(scrutinee)?;
                for a in arms {
                    if let Some(p) = &a.pattern {
                        validate_expr(p)?;
                    }
                    validate_stmts(&a.body)?;
                }
            }
            StmtKind::While { cond, body, .. } => {
                validate_expr(cond)?;
                validate_stmts(body)?;
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => validate_expr(e)?,
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
    Ok(())
}

fn validate_expr(expr: &Expr) -> Result<(), String> {
    match &expr.kind {
        ExprKind::ArrayRepeatConst(_, name) => Err(format!(
            "codegen: unresolved ArrayRepeatConst length constant '{}'",
            name
        )),
        ExprKind::ArrayRepeat(val, _) => validate_expr(val),
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                validate_expr(e)?;
            }
            Ok(())
        }
        ExprKind::BinOp(_, l, r) => {
            validate_expr(l)?;
            validate_expr(r)
        }
        ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => validate_expr(x),
        ExprKind::Cast(x, ty) => {
            validate_type(ty)?;
            validate_expr(x)
        }
        ExprKind::Index(a, i) => {
            validate_expr(a)?;
            validate_expr(i)
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                validate_expr(a)?;
            }
            Ok(())
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                validate_expr(v)?;
            }
            Ok(())
        }
        ExprKind::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                validate_expr(p)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

pub fn eval_program_consts(
    program: &Program,
    enums: &BTreeMap<String, BTreeMap<String, i64>>,
) -> Result<ConstEnv, String> {
    let mut decls: BTreeMap<String, &ConstDecl> = BTreeMap::new();
    for c in &program.consts {
        if decls.insert(c.name.clone(), c).is_some() {
            return Err(format!("codegen: duplicate const '{}'", c.name));
        }
    }
    let mut resolved: BTreeMap<String, ConstVal> = BTreeMap::new();
    let mut visiting: BTreeSet<String> = BTreeSet::new();

    for c in &program.consts {
        resolve_const_decl(&c.name, &decls, enums, &mut resolved, &mut visiting)?;
    }

    let mut env = ConstEnv::default();
    for c in &program.consts {
        let val = resolved
            .get(&c.name)
            .ok_or_else(|| format!("codegen: unresolved const '{}'", c.name))?;
        env.types.insert(c.name.clone(), c.ty.clone());
        match (&c.ty, val) {
            (Type::F32, ConstVal::Float(f)) => {
                env.floats.insert(c.name.clone(), (*f as f32).to_bits() as u64);
            }
            (Type::F64, ConstVal::Float(f)) => {
                env.floats.insert(c.name.clone(), f.to_bits());
            }
            (Type::F32, ConstVal::Int(n)) => {
                env.floats.insert(c.name.clone(), (*n as f32).to_bits() as u64);
            }
            (Type::F64, ConstVal::Int(n)) => {
                env.floats.insert(c.name.clone(), (*n as f64).to_bits());
            }
            (_, ConstVal::Float(_)) => {
                return Err(format!(
                    "codegen: float value for non-float const '{}'",
                    c.name
                ));
            }
            (Type::Bool, ConstVal::Bool(b)) => {
                env.bools.insert(c.name.clone(), *b);
            }
            (Type::Bool, ConstVal::Int(n)) => {
                env.bools.insert(c.name.clone(), *n != 0);
            }
            (Type::U8, ConstVal::Int(n)) => {
                if *n < 0 || *n > 255 {
                    return Err(format!(
                        "codegen: const '{}' of type u8 out of range (0..=255): {}",
                        c.name, n
                    ));
                }
                env.ints.insert(c.name.clone(), *n);
            }
            (_, ConstVal::Str(s)) => {
                env.strs.insert(c.name.clone(), s.clone());
            }
            (ty, ConstVal::Int(n)) => {
                if let Some((lo, hi)) = ty.int_bounds() {
                    if (*n as i128) < lo || (*n as i128) > hi {
                        return Err(format!(
                            "codegen: const '{}' of type {} out of range: {}",
                            c.name,
                            ty.display(),
                            n
                        ));
                    }
                }
                env.ints.insert(c.name.clone(), *n);
            }
            (_, ConstVal::Bool(b)) => {
                env.bools.insert(c.name.clone(), *b);
            }
        }
    }
    Ok(env)
}

fn resolve_const_decl(
    name: &str,
    decls: &BTreeMap<String, &ConstDecl>,
    enums: &BTreeMap<String, BTreeMap<String, i64>>,
    resolved: &mut BTreeMap<String, ConstVal>,
    visiting: &mut BTreeSet<String>,
) -> Result<ConstVal, String> {
    if let Some(v) = resolved.get(name) {
        return Ok(v.clone());
    }
    if !visiting.insert(name.to_string()) {
        return Err(format!("codegen: cyclic const definition '{}'", name));
    }
    let decl = decls
        .get(name)
        .ok_or_else(|| format!("codegen: unknown const '{}'", name))?;
    let val = eval_const_decl_expr(&decl.value, &decl.ty, decls, enums, resolved, visiting)?;
    visiting.remove(name);
    resolved.insert(name.to_string(), val.clone());
    Ok(val)
}

fn eval_const_decl_expr(
    e: &Expr,
    want: &Type,
    decls: &BTreeMap<String, &ConstDecl>,
    enums: &BTreeMap<String, BTreeMap<String, i64>>,
    resolved: &mut BTreeMap<String, ConstVal>,
    visiting: &mut BTreeSet<String>,
) -> Result<ConstVal, String> {
    match &e.kind {
        ExprKind::Float(bits) => Ok(ConstVal::Float(round_to(want, f64::from_bits(*bits)))),
        ExprKind::Cast(x, to) => {
            let v = eval_const_decl_expr(x, to, decls, enums, resolved, visiting)?;
            if to.is_float() {
                return Ok(ConstVal::Float(round_to(to, v.as_f64()?)));
            }
            if !to.is_integer() {
                return Err(format!("codegen: unsupported const cast to {}", to.display()));
            }
            let out = match v {
                ConstVal::Float(f) => {
                    eval_cast(f.to_bits() as i64, IrType::F64, ir_type_of(to))
                }
                other => canonical_int(other.as_i64()?, ir_type_of(to)),
            };
            Ok(ConstVal::Int(out))
        }
        ExprKind::Int(n) => Ok(ConstVal::Int(*n)),
        ExprKind::Bool(b) => Ok(ConstVal::Bool(*b)),
        ExprKind::Str(s) => Ok(ConstVal::Str(s.clone())),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            ..
        } => {
            if payload.is_some() {
                return Err(format!(
                    "codegen: payload enum variant {}::{} is not a scalar const expression",
                    enum_name, variant
                ));
            }
            let v = enums
                .get(enum_name)
                .and_then(|m| m.get(variant))
                .copied()
                .ok_or_else(|| {
                    format!("codegen: unknown scalar enum variant {}::{}", enum_name, variant)
                })?;
            Ok(ConstVal::Int(v))
        }
        ExprKind::Var(name) => resolve_const_decl(name, decls, enums, resolved, visiting),
        ExprKind::UnOp(UnOp::Neg, x) => {
            let inner = eval_const_decl_expr(x, want, decls, enums, resolved, visiting)?;
            if let ConstVal::Float(f) = inner {
                return Ok(ConstVal::Float(-f));
            }
            let v = inner.as_i64()?;
            let res = v
                .checked_neg()
                .ok_or_else(|| "codegen: integer overflow in const negation".to_string())?;
            Ok(ConstVal::Int(res))
        }
        ExprKind::UnOp(UnOp::Not, x) => {
            let v = eval_const_decl_expr(x, want, decls, enums, resolved, visiting)?;
            match v {
                ConstVal::Bool(b) => Ok(ConstVal::Bool(!b)),
                ConstVal::Int(n) => Ok(ConstVal::Bool(n == 0)),
                ConstVal::Str(_) => Err("codegen: cannot apply '!' to string const".to_string()),
                ConstVal::Float(_) => Err("codegen: cannot apply '!' to float const".to_string()),
            }
        }
        ExprKind::BinOp(BinOp::And, l, r) => {
            let lv = eval_const_decl_expr(l, want, decls, enums, resolved, visiting)?.as_i64()?;
            if lv == 0 {
                return Ok(ConstVal::Bool(false));
            }
            let rv = eval_const_decl_expr(r, want, decls, enums, resolved, visiting)?.as_i64()?;
            Ok(ConstVal::Bool(rv != 0))
        }
        ExprKind::BinOp(BinOp::Or, l, r) => {
            let lv = eval_const_decl_expr(l, want, decls, enums, resolved, visiting)?.as_i64()?;
            if lv != 0 {
                return Ok(ConstVal::Bool(true));
            }
            let rv = eval_const_decl_expr(r, want, decls, enums, resolved, visiting)?.as_i64()?;
            Ok(ConstVal::Bool(rv != 0))
        }
        ExprKind::BinOp(op, l, r) => {
            let lv = eval_const_decl_expr(l, want, decls, enums, resolved, visiting)?;
            let rv = eval_const_decl_expr(r, want, decls, enums, resolved, visiting)?;
            if matches!(lv, ConstVal::Float(_)) || matches!(rv, ConstVal::Float(_)) {
                let (a, b) = (lv.as_f64()?, rv.as_f64()?);
                return Ok(match op {
                    BinOp::Add => ConstVal::Float(round_to(want, a + b)),
                    BinOp::Sub => ConstVal::Float(round_to(want, a - b)),
                    BinOp::Mul => ConstVal::Float(round_to(want, a * b)),
                    BinOp::Div => ConstVal::Float(round_to(want, a / b)),
                    BinOp::Eq => ConstVal::Bool(a == b),
                    BinOp::Ne => ConstVal::Bool(a != b),
                    BinOp::Lt => ConstVal::Bool(a < b),
                    BinOp::Le => ConstVal::Bool(a <= b),
                    BinOp::Gt => ConstVal::Bool(a > b),
                    BinOp::Ge => ConstVal::Bool(a >= b),
                    _ => {
                        return Err(format!(
                            "codegen: operator '{}' is not defined on floats",
                            op.sym()
                        ))
                    }
                });
            }
            let a = lv.as_i64()?;
            let b = rv.as_i64()?;
            let res = checked_binop(*op, a, b)?;
            match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    Ok(ConstVal::Bool(res != 0))
                }
                _ => Ok(ConstVal::Int(res)),
            }
        }
        ExprKind::Call { callee, args, .. } if args.len() == 2 => {
            let a = eval_const_decl_expr(&args[0], want, decls, enums, resolved, visiting)?.as_i64()?;
            let b = eval_const_decl_expr(&args[1], want, decls, enums, resolved, visiting)?.as_i64()?;
            match callee.as_str() {
                "min" => Ok(ConstVal::Int(a.min(b))),
                "max" => Ok(ConstVal::Int(a.max(b))),
                "sat_sub" => Ok(ConstVal::Int(a.saturating_sub(b).max(0))),
                "wrapping_add" => Ok(ConstVal::Int(a.wrapping_add(b))),
                "wrapping_sub" => Ok(ConstVal::Int(a.wrapping_sub(b))),
                "wrapping_mul" => Ok(ConstVal::Int(a.wrapping_mul(b))),
                _ => Err(format!("codegen: non-const call '{}' in const expr", callee)),
            }
        }
        ExprKind::Call { callee, args, .. } if callee == "str.len" && args.len() == 1 => {
            let v = eval_const_decl_expr(&args[0], want, decls, enums, resolved, visiting)?;
            match v {
                ConstVal::Str(s) => Ok(ConstVal::Int(s.len() as i64)),
                _ => Err("codegen: str.len expects a string constant".to_string()),
            }
        }
        _ => Err(format!("codegen: non-const expression '{}'", e.to_source())),
    }
}

pub fn checked_binop(op: BinOp, a: i64, b: i64) -> Result<i64, String> {
    match op {
        BinOp::Add => a
            .checked_add(b)
            .ok_or_else(|| "codegen: integer overflow in const addition".to_string()),
        BinOp::Sub => a
            .checked_sub(b)
            .ok_or_else(|| "codegen: integer overflow in const subtraction".to_string()),
        BinOp::Mul => a
            .checked_mul(b)
            .ok_or_else(|| "codegen: integer overflow in const multiplication".to_string()),
        BinOp::Div => {
            if b == 0 {
                return Err("codegen: division by zero in const expression".to_string());
            }
            a.checked_div(b)
                .ok_or_else(|| "codegen: integer overflow in const division".to_string())
        }
        BinOp::Mod => {
            if b == 0 {
                return Err("codegen: modulo by zero in const expression".to_string());
            }
            a.checked_rem(b)
                .ok_or_else(|| "codegen: integer overflow in const modulo".to_string())
        }
        BinOp::BitAnd => Ok(a & b),
        BinOp::BitOr => Ok(a | b),
        BinOp::BitXor => Ok(a ^ b),
        BinOp::Shl => {
            if !(0..64).contains(&b) {
                return Err(format!("codegen: const shift left out of range: {}", b));
            }
            a.checked_shl(b as u32)
                .ok_or_else(|| "codegen: shift overflow in const shl".to_string())
        }
        BinOp::Shr => {
            if !(0..64).contains(&b) {
                return Err(format!("codegen: const shift right out of range: {}", b));
            }
            (a as u64)
                .checked_shr(b as u32)
                .map(|u| u as i64)
                .ok_or_else(|| "codegen: shift overflow in const shr".to_string())
        }
        BinOp::Eq => Ok(if a == b { 1 } else { 0 }),
        BinOp::Ne => Ok(if a != b { 1 } else { 0 }),
        BinOp::Lt => Ok(if a < b { 1 } else { 0 }),
        BinOp::Le => Ok(if a <= b { 1 } else { 0 }),
        BinOp::Gt => Ok(if a > b { 1 } else { 0 }),
        BinOp::Ge => Ok(if a >= b { 1 } else { 0 }),
        BinOp::And => Ok(if a != 0 && b != 0 { 1 } else { 0 }),
        BinOp::Or => Ok(if a != 0 || b != 0 { 1 } else { 0 }),
    }
}

/// Checked compile-time constant folding for expressions inside function bodies.
/// Never uses silent `wrapping_*` on normal operators (returns `None` on overflow/shift>=64/div0).
pub fn eval_checked_const_i64<F>(
    e: &Expr,
    enums: &BTreeMap<String, BTreeMap<String, i64>>,
    consts: &ConstEnv,
    lookup_local_const: &F,
) -> Option<i64>
where
    F: Fn(&str) -> Option<Option<i64>>, // Some(Some(v)) = inline const local, Some(None) = runtime local (shadows const), None = not a local
{
    match &e.kind {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Bool(b) => Some(if *b { 1 } else { 0 }),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: None,
            ..
        } => enums.get(enum_name)?.get(variant).copied(),
        ExprKind::Var(name) => match lookup_local_const(name) {
            Some(Some(v)) => Some(v),
            Some(None) => None, // shadowed by runtime local/param
            None => consts.get_i64(name),
        },
        ExprKind::UnOp(UnOp::Neg, x) => {
            eval_checked_const_i64(x, enums, consts, lookup_local_const)?.checked_neg()
        }
        ExprKind::UnOp(UnOp::Not, x) => Some(
            if eval_checked_const_i64(x, enums, consts, lookup_local_const)? == 0 {
                1
            } else {
                0
            },
        ),
        ExprKind::BinOp(BinOp::And, l, r) => {
            let a = eval_checked_const_i64(l, enums, consts, lookup_local_const)?;
            if a == 0 {
                return Some(0);
            }
            let b = eval_checked_const_i64(r, enums, consts, lookup_local_const)?;
            Some(if b != 0 { 1 } else { 0 })
        }
        ExprKind::BinOp(BinOp::Or, l, r) => {
            let a = eval_checked_const_i64(l, enums, consts, lookup_local_const)?;
            if a != 0 {
                return Some(1);
            }
            let b = eval_checked_const_i64(r, enums, consts, lookup_local_const)?;
            Some(if b != 0 { 1 } else { 0 })
        }
        ExprKind::BinOp(op, l, r) => {
            let a = eval_checked_const_i64(l, enums, consts, lookup_local_const)?;
            let b = eval_checked_const_i64(r, enums, consts, lookup_local_const)?;
            checked_binop(*op, a, b).ok()
        }
        ExprKind::Call { callee, args, .. } if args.len() == 2 => {
            let a = eval_checked_const_i64(&args[0], enums, consts, lookup_local_const)?;
            let b = eval_checked_const_i64(&args[1], enums, consts, lookup_local_const)?;
            match callee.as_str() {
                "min" => Some(a.min(b)),
                "max" => Some(a.max(b)),
                "sat_sub" => Some(a.saturating_sub(b).max(0)),
                "wrapping_add" => Some(a.wrapping_add(b)),
                "wrapping_sub" => Some(a.wrapping_sub(b)),
                "wrapping_mul" => Some(a.wrapping_mul(b)),
                _ => None,
            }
        }
        ExprKind::Call { callee, args, .. } if callee == "str.len" && args.len() == 1 => {
            match &args[0].kind {
                ExprKind::Str(s) => Some(s.len() as i64),
                ExprKind::Var(name) if lookup_local_const(name).is_none() => {
                    consts.get_str(name).map(|s| s.len() as i64)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

#[derive(Debug, Clone)]
pub struct StructLayout {
    pub size: i32,
    pub align: i32,
    pub fields: Vec<(String, i32, Type)>,
    pub field_map: BTreeMap<String, (i32, Type)>,
}

#[derive(Debug, Clone)]
pub struct EnumLayout {
    pub variants: BTreeMap<String, (i64, Option<Type>)>,
    pub payload_offset: i32, // always 8
    pub total_size: i32,     // align_up(8 + max_payload_size, align)
    pub align: i32,          // >= 8
}

#[derive(Debug, Clone, Default)]
pub struct TypeLayouts {
    pub structs: BTreeMap<String, StructLayout>,
    pub struct_decls: BTreeMap<String, StructDecl>,
    pub enums: BTreeMap<String, EnumLayout>, // ONLY payload enums (`has_payloads() == true`)
}

pub fn align_up_i32(val: i32, align: i32) -> Result<i32, String> {
    if align <= 1 {
        return Ok(val);
    }
    let mask = align - 1;
    val.checked_add(mask)
        .map(|v| v & !mask)
        .ok_or_else(|| "codegen: type size overflow during alignment".to_string())
}

impl TypeLayouts {
    pub fn build(program: &Program) -> Result<Self, String> {
        let mut struct_decls = BTreeMap::new();
        for s in &program.structs {
            struct_decls.insert(s.name.clone(), s.clone());
        }
        let mut enum_decls = BTreeMap::new();
        for e in builtin_os_result_enums() {
            enum_decls.insert(e.name.clone(), e);
        }
        for e in &program.enums {
            enum_decls.insert(e.name.clone(), e.clone());
        }
        let mut structs = BTreeMap::new();
        let mut enums = BTreeMap::new();
        let mut visiting = BTreeSet::new();
        for s in &program.structs {
            Self::compute_struct(
                &s.name,
                &struct_decls,
                &enum_decls,
                &mut structs,
                &mut enums,
                &mut visiting,
            )?;
        }
        for e in enum_decls.values() {
            if e.has_payloads() {
                Self::compute_enum(
                    &e.name,
                    &struct_decls,
                    &enum_decls,
                    &mut structs,
                    &mut enums,
                    &mut visiting,
                )?;
            }
        }
        Ok(Self {
            structs,
            struct_decls,
            enums,
        })
    }

    pub fn is_payload_enum(&self, name: &str) -> bool {
        self.enums.contains_key(name)
    }

    pub fn is_aggregate_type(&self, ty: &Type) -> bool {
        match ty {
            Type::Array(_, _) | Type::Struct(_) => true,
            Type::Enum(name) => self.is_payload_enum(name),
            _ => false,
        }
    }

    pub fn is_scalar8_type(&self, ty: &Type) -> bool {
        match ty {
            Type::I64 | Type::U64 | Type::Usize | Type::F64 => true,
            Type::Bool | Type::Unit | Type::Resource { .. } => true,
            Type::Enum(name) => !self.is_payload_enum(name),
            _ => false,
        }
    }

    fn compute_struct(
        name: &str,
        struct_decls: &BTreeMap<String, StructDecl>,
        enum_decls: &BTreeMap<String, EnumDecl>,
        computed_structs: &mut BTreeMap<String, StructLayout>,
        computed_enums: &mut BTreeMap<String, EnumLayout>,
        visiting: &mut BTreeSet<String>,
    ) -> Result<StructLayout, String> {
        if let Some(l) = computed_structs.get(name) {
            return Ok(l.clone());
        }
        let visit_key = format!("struct:{}", name);
        if !visiting.insert(visit_key.clone()) {
            return Err(format!("codegen: cyclic struct definition '{}'", name));
        }
        let decl = struct_decls
            .get(name)
            .ok_or_else(|| format!("codegen: unknown struct '{}'", name))?;
        let mut cur_off: i32 = 0;
        let mut max_align: i32 = 1;
        let mut fields = Vec::with_capacity(decl.fields.len());
        let mut field_map = BTreeMap::new();

        for (fname, fty) in &decl.fields {
            let (fsize, falign) = Self::compute_type_size_align(
                fty,
                struct_decls,
                enum_decls,
                computed_structs,
                computed_enums,
                visiting,
            )?;
            let off = align_up_i32(cur_off, falign)?;
            fields.push((fname.clone(), off, fty.clone()));
            field_map.insert(fname.clone(), (off, fty.clone()));
            cur_off = off
                .checked_add(fsize)
                .ok_or_else(|| format!("codegen: struct '{}' size overflow", name))?;
            if falign > max_align {
                max_align = falign;
            }
        }

        let size = if fields.is_empty() {
            1
        } else {
            align_up_i32(cur_off, max_align)?
        };
        let layout = StructLayout {
            size,
            align: max_align,
            fields,
            field_map,
        };
        visiting.remove(&visit_key);
        computed_structs.insert(name.to_string(), layout.clone());
        Ok(layout)
    }

    fn compute_enum(
        name: &str,
        struct_decls: &BTreeMap<String, StructDecl>,
        enum_decls: &BTreeMap<String, EnumDecl>,
        computed_structs: &mut BTreeMap<String, StructLayout>,
        computed_enums: &mut BTreeMap<String, EnumLayout>,
        visiting: &mut BTreeSet<String>,
    ) -> Result<Option<EnumLayout>, String> {
        if let Some(l) = computed_enums.get(name) {
            return Ok(Some(l.clone()));
        }
        let decl = match enum_decls.get(name) {
            Some(d) => d,
            None => return Ok(None),
        };
        if !decl.has_payloads() {
            return Ok(None);
        }
        let visit_key = format!("enum:{}", name);
        if !visiting.insert(visit_key.clone()) {
            return Err(format!("codegen: cyclic enum definition '{}'", name));
        }

        let mut variants = BTreeMap::new();
        let mut max_payload_size: i32 = 0;
        let mut max_align: i32 = 8;

        for v in &decl.variants {
            if let Some(ref pty) = v.payload {
                let (psize, palign) = Self::compute_type_size_align(
                    pty,
                    struct_decls,
                    enum_decls,
                    computed_structs,
                    computed_enums,
                    visiting,
                )?;
                if psize > max_payload_size {
                    max_payload_size = psize;
                }
                if palign > max_align {
                    max_align = palign;
                }
            }
            variants.insert(v.name.clone(), (v.discriminant, v.payload.clone()));
        }

        let raw_total = 8i32
            .checked_add(max_payload_size)
            .ok_or_else(|| format!("codegen: enum '{}' size overflow", name))?;
        let total_size = align_up_i32(raw_total, max_align)?;
        let layout = EnumLayout {
            variants,
            payload_offset: 8,
            total_size,
            align: max_align,
        };
        visiting.remove(&visit_key);
        computed_enums.insert(name.to_string(), layout.clone());
        Ok(Some(layout))
    }

    fn compute_type_size_align(
        ty: &Type,
        struct_decls: &BTreeMap<String, StructDecl>,
        enum_decls: &BTreeMap<String, EnumDecl>,
        computed_structs: &mut BTreeMap<String, StructLayout>,
        computed_enums: &mut BTreeMap<String, EnumLayout>,
        visiting: &mut BTreeSet<String>,
    ) -> Result<(i32, i32), String> {
        if let Some(size) = scalar_size(ty) {
            return Ok((size, size));
        }
        match ty {
            Type::Enum(ename) => {
                if let Some(l) = Self::compute_enum(
                    ename,
                    struct_decls,
                    enum_decls,
                    computed_structs,
                    computed_enums,
                    visiting,
                )? {
                    Ok((l.total_size, l.align))
                } else {
                    Ok((8, 8))
                }
            }
            Type::Slice(_) => Ok((16, 8)),
            Type::NamedArray(_, name) => Err(format!(
                "codegen: unresolved NamedArray length constant '{}'",
                name
            )),
            Type::Array(elem, n) => {
                let (esize, ealign) = Self::compute_type_size_align(
                    elem,
                    struct_decls,
                    enum_decls,
                    computed_structs,
                    computed_enums,
                    visiting,
                )?;
                let n_i32 = i32::try_from(*n)
                    .map_err(|_| "codegen: array length exceeds i32::MAX".to_string())?;
                let total = esize
                    .checked_mul(n_i32)
                    .ok_or_else(|| "codegen: array byte size overflow".to_string())?;
                Ok((total, ealign))
            }
            Type::Struct(sname) => {
                let l = Self::compute_struct(
                    sname,
                    struct_decls,
                    enum_decls,
                    computed_structs,
                    computed_enums,
                    visiting,
                )?;
                Ok((l.size, l.align))
            }
            _ => Err(format!("codegen: unsupported type '{}'", ty.display())),
        }
    }

    pub fn type_size(&self, ty: &Type) -> Result<i32, String> {
        if let Some(size) = scalar_size(ty) {
            return Ok(size);
        }
        match ty {
            Type::Enum(ename) => Ok(self.enums.get(ename).map(|l| l.total_size).unwrap_or(8)),
            Type::Slice(_) => Ok(16),
            Type::NamedArray(_, name) => Err(format!(
                "codegen: unresolved NamedArray length constant '{}'",
                name
            )),
            Type::Array(elem, n) => {
                let esize = self.type_size(elem)?;
                let n_i32 = i32::try_from(*n)
                    .map_err(|_| "codegen: array length exceeds i32::MAX".to_string())?;
                esize
                    .checked_mul(n_i32)
                    .ok_or_else(|| "codegen: array byte size overflow".to_string())
            }
            Type::Struct(sname) => self
                .structs
                .get(sname)
                .map(|l| l.size)
                .ok_or_else(|| format!("codegen: unknown struct '{}'", sname)),
            _ => Err(format!("codegen: unsupported type '{}'", ty.display())),
        }
    }

    pub fn resolve_field_chain(
        &self,
        base_ty: &Type,
        fields: &[String],
    ) -> Result<(i32, Type), String> {
        let mut total_off: i32 = 0;
        let mut cur_ty = base_ty.clone();
        for fname in fields {
            match &cur_ty {
                Type::Struct(sname) => {
                    let layout = self
                        .structs
                        .get(sname)
                        .ok_or_else(|| format!("codegen: unknown struct '{}'", sname))?;
                    let (foff, fty) = layout
                        .field_map
                        .get(fname)
                        .ok_or_else(|| format!("codegen: unknown field '{}.{}'", sname, fname))?;
                    total_off = total_off
                        .checked_add(*foff)
                        .ok_or_else(|| "codegen: field offset overflow".to_string())?;
                    cur_ty = fty.clone();
                }
                Type::Slice(_) if fname == "ptr" => {
                    cur_ty = Type::I64;
                }
                Type::Slice(_) if fname == "len" => {
                    total_off = total_off
                        .checked_add(8)
                        .ok_or_else(|| "codegen: field offset overflow".to_string())?;
                    cur_ty = Type::I64;
                }
                other => {
                    return Err(format!(
                        "codegen: cannot access field '{}' on type '{}'",
                        fname,
                        other.display()
                    ));
                }
            }
        }
        Ok((total_off, cur_ty))
    }
}

pub fn flatten_field_access<'a>(mut expr: &'a Expr) -> (&'a Expr, Vec<String>) {
    let mut fields = Vec::new();
    while let ExprKind::FieldAccess(inner, fname) = &expr.kind {
        fields.push(fname.clone());
        expr = inner;
    }
    fields.reverse();
    (expr, fields)
}

pub fn infer_expr_type_with_env(
    expr: &Expr,
    fn_sigs: &BTreeMap<String, FnDecl>,
    var_tys: &BTreeMap<String, Type>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Option<Type> {
    let infer = |e: &Expr| infer_expr_type_with_env(e, fn_sigs, var_tys, layouts, consts);
    match &expr.kind {
        ExprKind::Int(_) => Some(Type::I64),
        ExprKind::Float(_) => Some(Type::F64),
        ExprKind::Cast(_, ty) => Some(ty.clone()),
        ExprKind::UnOp(UnOp::Neg, x) => Some(match infer(x) {
            Some(Type::U8) | None => Type::I64,
            Some(ty) => ty,
        }),
        ExprKind::Bool(_) => Some(Type::Bool),
        ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
        ExprKind::Unit => Some(Type::Unit),
        ExprKind::EnumVariant { enum_name, .. } => Some(Type::Enum(enum_name.clone())),
        ExprKind::StructLit { name, .. } => Some(Type::Struct(name.clone())),
        ExprKind::NewResource { name, state } => Some(Type::Resource {
            name: name.clone(),
            state: state.clone(),
        }),
        ExprKind::Var(name) => {
            if let Some(ty) = var_tys.get(name) {
                return Some(ty.clone());
            }
            if consts.strs.contains_key(name) {
                return Some(Type::Slice(Box::new(Type::U8)));
            }
            if consts.bools.contains_key(name) {
                return Some(Type::Bool);
            }
            if let Some(ty) = consts.types.get(name) {
                return Some(match ty {
                    Type::U8 => Type::I64,
                    other => other.clone(),
                });
            }
            if consts.ints.contains_key(name) {
                return Some(Type::I64);
            }
            None
        }
        ExprKind::ArrayLit(elems) => {
            let elem_ty = elems
                .iter()
                .find(|e| !is_numeric_literal(e))
                .or_else(|| elems.first())
                .and_then(|e| infer_expr_type_with_env(e, fn_sigs, var_tys, layouts, consts))
                .unwrap_or(Type::I64);
            Some(Type::Array(Box::new(elem_ty), elems.len()))
        }
        ExprKind::ArrayRepeat(val, n) => {
            let elem_ty = infer_expr_type_with_env(val, fn_sigs, var_tys, layouts, consts)
                .unwrap_or(Type::I64);
            Some(Type::Array(Box::new(elem_ty), *n))
        }
        ExprKind::FieldAccess(_, _) => {
            let (root, fields) = flatten_field_access(expr);
            let root_ty = infer_expr_type_with_env(root, fn_sigs, var_tys, layouts, consts)?;
            layouts
                .resolve_field_chain(&root_ty, &fields)
                .ok()
                .map(|(_, ty)| ty)
        }
        ExprKind::Index(arr, _) => {
            match infer_expr_type_with_env(arr, fn_sigs, var_tys, layouts, consts)? {
                Type::Array(elem, _) | Type::Slice(elem) => Some(*elem),
                _ => None,
            }
        }
        ExprKind::UnOp(UnOp::Not, _) => Some(Type::Bool),
        ExprKind::BinOp(op, _, _) => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or => Some(Type::Bool),
            _ => {
                let ExprKind::BinOp(_, l, r) = &expr.kind else {
                    return None;
                };
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                Some(common_result_type(l, r, shift, &infer))
            }
        },
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                if args.len() == 2 && !fn_sigs.contains_key(callee) =>
            {
                Some(common_result_type(&args[0], &args[1], false, &infer))
            }
            "slice.from_buf" | "slice.from_str" => Some(Type::Slice(Box::new(Type::U8))),
            "slice.from_array" => {
                let arg_ty = args
                    .first()
                    .and_then(|a| infer_expr_type_with_env(a, fn_sigs, var_tys, layouts, consts))?;
                match arg_ty {
                    Type::Array(elem, _) | Type::Slice(elem) => Some(Type::Slice(elem)),
                    _ => None,
                }
            }
            "slice.sub" => args
                .first()
                .and_then(|a| infer_expr_type_with_env(a, fn_sigs, var_tys, layouts, consts)),
            "slice.load_u8" | "mem.load_u8" => Some(Type::U8),
            "fs.open" => Some(Type::Enum("FileResult".to_string())),
            "net.tcp_listen" => Some(Type::Enum("TcpListenerResult".to_string())),
            "net.tcp_accept" | "net.tcp_connect" => {
                Some(Type::Enum("TcpStreamResult".to_string()))
            }
            "slice.load_i64"
            | "slice.len"
            | "slice.ptr"
            | "mem.load_i64"
            | "mem.load_u64"
            | "str.ptr"
            | "str.len"
            | "fs.read"
            | "fs.write"
            | "fs.close"
            | "net.send"
            | "net.recv"
            | "net.close"
            | "os.exec_sh" => Some(Type::I64),
            "slice.store_u8" | "slice.store_i64" | "mem.store_u8" | "mem.store_i64"
            | "mem.store_u64" => Some(Type::Unit),
            _ => fn_sigs.get(callee).map(|f| f.ret_ty.clone()),
        },
        _ => Some(Type::I64),
    }
}

fn common_result_type(
    l: &Expr,
    r: &Expr,
    shift: bool,
    infer: &dyn Fn(&Expr) -> Option<Type>,
) -> Type {
    let widen = |t: Type| if t == Type::U8 { Type::I64 } else { t };
    let (ll, rl) = (is_numeric_literal(l), is_numeric_literal(r));
    if ll && (rl || shift) {
        return if has_float_literal(l) || has_float_literal(r) {
            Type::F64
        } else {
            Type::I64
        };
    }
    let lt = || infer(l).unwrap_or(Type::I64);
    let rt = || infer(r).unwrap_or(Type::I64);
    if shift || rl {
        return widen(lt());
    }
    if ll {
        return widen(rt());
    }
    let (a, b) = (lt(), rt());
    if a == b {
        return widen(a);
    }
    if matches!(a, Type::U8 | Type::I64) && matches!(b, Type::U8 | Type::I64) {
        return Type::I64;
    }
    if a.can_widen_to(&b) {
        b
    } else {
        a
    }
}

/// DX Fix #2: Infers the real type of an untyped `let` binding (which the parser defaults to `Type::I64`)
/// from `Call` return types, `FieldAccess`, `EnumVariant`, `StructLit`, `Var`, `slice.*` builtins, etc.
pub fn infer_effective_let_type(
    declared_ty: &Type,
    value: &Expr,
    fn_sigs: &BTreeMap<String, FnDecl>,
    var_tys: &BTreeMap<String, Type>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Type {
    if *declared_ty != Type::Infer {
        return declared_ty.clone();
    }
    match infer_expr_type_with_env(value, fn_sigs, var_tys, layouts, consts) {
        Some(Type::U8) | Some(Type::Infer) | None => Type::I64,
        Some(ty) => ty,
    }
}

/// Resolves the payload binding type for a `MatchArm` such as `Event::Delta(s) => ...`.
pub fn resolve_match_arm_binding_type(
    arm: &MatchArm,
    layouts: &TypeLayouts,
) -> Option<(String, Type)> {
    let bname = arm.binding.as_ref()?;
    let pat = arm.pattern.as_ref()?;
    if let ExprKind::EnumVariant {
        enum_name, variant, ..
    } = &pat.kind
    {
        let elayout = layouts.enums.get(enum_name)?;
        let (_, payload_ty_opt) = elayout.variants.get(variant)?;
        let pty = payload_ty_opt.as_ref()?;
        Some((bname.clone(), pty.clone()))
    } else {
        None
    }
}

/// DX Fix #2 for `LetMatch`: when `declared_ty == Type::I64`, infers the real type from the first
/// non-diverging arm's trailing `StmtKind::Expr(e)` (with arm payload bindings & prefix `let`s in scope).
pub fn infer_effective_let_match_type(
    declared_ty: &Type,
    arms: &[MatchArm],
    fn_sigs: &BTreeMap<String, FnDecl>,
    var_tys: &BTreeMap<String, Type>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Type {
    if *declared_ty != Type::Infer {
        return declared_ty.clone();
    }
    let mut literal_ty = None;
    for arm in arms {
        let mut arm_vars = var_tys.clone();
        if let Some((bname, bty)) = resolve_match_arm_binding_type(arm, layouts) {
            arm_vars.insert(bname, bty);
        }
        let Some((last, prefix)) = arm.body.split_last() else {
            continue;
        };
        for s in prefix {
            match &s.kind {
                StmtKind::Let {
                    name, ty, value, ..
                } => {
                    let eff = infer_effective_let_type(
                        ty, value, fn_sigs, &arm_vars, layouts, consts,
                    );
                    arm_vars.insert(name.clone(), eff);
                }
                StmtKind::LetMatch { name, ty, arms, .. } => {
                    let eff = infer_effective_let_match_type(
                        ty, arms, fn_sigs, &arm_vars, layouts, consts,
                    );
                    arm_vars.insert(name.clone(), eff);
                }
                _ => {}
            }
        }
        if let StmtKind::Expr(val) = &last.kind {
            let ty = infer_effective_let_type(
                declared_ty,
                val,
                fn_sigs,
                &arm_vars,
                layouts,
                consts,
            );
            if !is_numeric_literal(val) {
                return ty;
            }
            if literal_ty.is_none() || ty == Type::F64 {
                literal_ty = Some(ty);
            }
        }
    }
    literal_ty.unwrap_or(Type::I64)
}
