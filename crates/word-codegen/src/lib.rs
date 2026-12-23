pub mod aarch64;
pub mod macho64;
pub mod pe64;
pub mod c_header;
pub mod wasm;
pub mod x64;

use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;

#[derive(Debug, Clone, Default)]
pub(crate) struct ConstEnv {
    pub ints: BTreeMap<String, i64>,
    pub bools: BTreeMap<String, bool>,
    pub strs: BTreeMap<String, String>,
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
}

impl ConstVal {
    fn as_i64(&self) -> Result<i64, String> {
        match self {
            ConstVal::Int(v) => Ok(*v),
            ConstVal::Bool(b) => Ok(if *b { 1 } else { 0 }),
            ConstVal::Str(_) => Err("codegen: cannot use string const as integer".to_string()),
        }
    }
}

pub(crate) fn build_enum_map(program: &Program) -> BTreeMap<String, BTreeMap<String, i64>> {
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
pub(crate) fn build_scalar_enum_map(program: &Program) -> BTreeMap<String, BTreeMap<String, i64>> {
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

pub(crate) fn validate_program_ast(program: &Program) -> Result<(), String> {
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
    Ok(())
}

fn validate_type(ty: &Type) -> Result<(), String> {
    match ty {
        Type::NamedArray(_, name) => Err(format!(
            "codegen: unresolved NamedArray length constant '{}'",
            name
        )),
        Type::Array(elem, _) | Type::Slice(elem) => validate_type(elem),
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

pub(crate) fn eval_program_consts(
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
        match (&c.ty, val) {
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
            (_, ConstVal::Int(n)) => {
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
    let val = eval_const_decl_expr(&decl.value, decls, enums, resolved, visiting)?;
    visiting.remove(name);
    resolved.insert(name.to_string(), val.clone());
    Ok(val)
}

fn eval_const_decl_expr(
    e: &Expr,
    decls: &BTreeMap<String, &ConstDecl>,
    enums: &BTreeMap<String, BTreeMap<String, i64>>,
    resolved: &mut BTreeMap<String, ConstVal>,
    visiting: &mut BTreeSet<String>,
) -> Result<ConstVal, String> {
    match &e.kind {
        ExprKind::Int(n) => Ok(ConstVal::Int(*n)),
        ExprKind::Bool(b) => Ok(ConstVal::Bool(*b)),
        ExprKind::Str(s) => Ok(ConstVal::Str(s.clone())),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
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
            let v = eval_const_decl_expr(x, decls, enums, resolved, visiting)?.as_i64()?;
            let res = v
                .checked_neg()
                .ok_or_else(|| "codegen: integer overflow in const negation".to_string())?;
            Ok(ConstVal::Int(res))
        }
        ExprKind::UnOp(UnOp::Not, x) => {
            let v = eval_const_decl_expr(x, decls, enums, resolved, visiting)?;
            match v {
                ConstVal::Bool(b) => Ok(ConstVal::Bool(!b)),
                ConstVal::Int(n) => Ok(ConstVal::Bool(n == 0)),
                ConstVal::Str(_) => Err("codegen: cannot apply '!' to string const".to_string()),
            }
        }
        ExprKind::BinOp(BinOp::And, l, r) => {
            let lv = eval_const_decl_expr(l, decls, enums, resolved, visiting)?.as_i64()?;
            if lv == 0 {
                return Ok(ConstVal::Bool(false));
            }
            let rv = eval_const_decl_expr(r, decls, enums, resolved, visiting)?.as_i64()?;
            Ok(ConstVal::Bool(rv != 0))
        }
        ExprKind::BinOp(BinOp::Or, l, r) => {
            let lv = eval_const_decl_expr(l, decls, enums, resolved, visiting)?.as_i64()?;
            if lv != 0 {
                return Ok(ConstVal::Bool(true));
            }
            let rv = eval_const_decl_expr(r, decls, enums, resolved, visiting)?.as_i64()?;
            Ok(ConstVal::Bool(rv != 0))
        }
        ExprKind::BinOp(op, l, r) => {
            let a = eval_const_decl_expr(l, decls, enums, resolved, visiting)?.as_i64()?;
            let b = eval_const_decl_expr(r, decls, enums, resolved, visiting)?.as_i64()?;
            let res = checked_binop(*op, a, b)?;
            match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    Ok(ConstVal::Bool(res != 0))
                }
                _ => Ok(ConstVal::Int(res)),
            }
        }
        ExprKind::Call { callee, args } if args.len() == 2 => {
            let a = eval_const_decl_expr(&args[0], decls, enums, resolved, visiting)?.as_i64()?;
            let b = eval_const_decl_expr(&args[1], decls, enums, resolved, visiting)?.as_i64()?;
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
        ExprKind::Call { callee, args } if callee == "str.len" && args.len() == 1 => {
            let v = eval_const_decl_expr(&args[0], decls, enums, resolved, visiting)?;
            match v {
                ConstVal::Str(s) => Ok(ConstVal::Int(s.len() as i64)),
                _ => Err("codegen: str.len expects a string constant".to_string()),
            }
        }
        _ => Err(format!("codegen: non-const expression '{}'", e.to_source())),
    }
}

pub(crate) fn checked_binop(op: BinOp, a: i64, b: i64) -> Result<i64, String> {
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
pub(crate) fn eval_checked_const_i64<F>(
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
        ExprKind::Call { callee, args } if args.len() == 2 => {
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
        ExprKind::Call { callee, args } if callee == "str.len" && args.len() == 1 => {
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
pub(crate) struct StructLayout {
    pub size: i32,
    pub align: i32,
    pub fields: Vec<(String, i32, Type)>,
    pub field_map: BTreeMap<String, (i32, Type)>,
}

#[derive(Debug, Clone)]
pub(crate) struct EnumLayout {
    pub variants: BTreeMap<String, (i64, Option<Type>)>,
    pub payload_offset: i32, // always 8
    pub total_size: i32,     // align_up(8 + max_payload_size, align)
    pub align: i32,          // >= 8
}

#[derive(Debug, Clone, Default)]
pub(crate) struct TypeLayouts {
    pub structs: BTreeMap<String, StructLayout>,
    pub struct_decls: BTreeMap<String, StructDecl>,
    pub enums: BTreeMap<String, EnumLayout>, // ONLY payload enums (`has_payloads() == true`)
}

pub(crate) fn align_up_i32(val: i32, align: i32) -> Result<i32, String> {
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
        for e in &program.enums {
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
            Type::I64 | Type::Bool | Type::Unit | Type::Resource { .. } => true,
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
        match ty {
            Type::U8 => Ok((1, 1)),
            Type::I64 | Type::Bool | Type::Unit | Type::Resource { .. } => Ok((8, 8)),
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
        }
    }

    pub fn type_size(&self, ty: &Type) -> Result<i32, String> {
        match ty {
            Type::U8 => Ok(1),
            Type::I64 | Type::Bool | Type::Unit | Type::Resource { .. } => Ok(8),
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

pub(crate) fn flatten_field_access<'a>(mut expr: &'a Expr) -> (&'a Expr, Vec<String>) {
    let mut fields = Vec::new();
    while let ExprKind::FieldAccess(inner, fname) = &expr.kind {
        fields.push(fname.clone());
        expr = inner;
    }
    fields.reverse();
    (expr, fields)
}

pub(crate) fn infer_expr_type_with_env(
    expr: &Expr,
    fn_sigs: &BTreeMap<String, FnDecl>,
    var_tys: &BTreeMap<String, Type>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Option<Type> {
    match &expr.kind {
        ExprKind::Int(_) => Some(Type::I64),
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
            if consts.ints.contains_key(name) {
                return Some(Type::I64);
            }
            None
        }
        ExprKind::ArrayLit(elems) => {
            let elem_ty = elems
                .first()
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
            _ => Some(Type::I64),
        },
        ExprKind::Call { callee, args } => match callee.as_str() {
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
            "slice.load_i64"
            | "slice.len"
            | "slice.ptr"
            | "mem.load_i64"
            | "mem.load_u64"
            | "str.ptr"
            | "str.len"
            | "fs.open"
            | "fs.read"
            | "fs.write"
            | "fs.close"
            | "net.tcp_listen"
            | "net.tcp_accept"
            | "net.tcp_connect"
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

/// DX Fix #2: Infers the real type of an untyped `let` binding (which the parser defaults to `Type::I64`)
/// from `Call` return types, `FieldAccess`, `EnumVariant`, `StructLit`, `Var`, `slice.*` builtins, etc.
pub(crate) fn infer_effective_let_type(
    declared_ty: &Type,
    value: &Expr,
    fn_sigs: &BTreeMap<String, FnDecl>,
    var_tys: &BTreeMap<String, Type>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Type {
    if *declared_ty != Type::I64 {
        return declared_ty.clone();
    }
    match infer_expr_type_with_env(value, fn_sigs, var_tys, layouts, consts) {
        Some(
            ty @ (Type::Struct(_)
            | Type::Enum(_)
            | Type::Slice(_)
            | Type::Bool
            | Type::U8
            | Type::Array(_, _)
            | Type::Resource { .. }),
        ) => ty,
        _ => Type::I64,
    }
}

/// Resolves the payload binding type for a `MatchArm` such as `Event::Delta(s) => ...`.
pub(crate) fn resolve_match_arm_binding_type(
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
pub(crate) fn infer_effective_let_match_type(
    declared_ty: &Type,
    arms: &[MatchArm],
    fn_sigs: &BTreeMap<String, FnDecl>,
    var_tys: &BTreeMap<String, Type>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Type {
    if *declared_ty != Type::I64 {
        return declared_ty.clone();
    }
    for arm in arms {
        let mut arm_vars = var_tys.clone();
        if let Some((bname, bty)) = resolve_match_arm_binding_type(arm, layouts) {
            arm_vars.insert(bname, bty);
        }
        if let Some((last, prefix)) = arm.body.split_last() {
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
                    StmtKind::LetMatch {
                        name, ty, arms, ..
                    } => {
                        let eff = infer_effective_let_match_type(
                            ty, arms, fn_sigs, &arm_vars, layouts, consts,
                        );
                        arm_vars.insert(name.clone(), eff);
                    }
                    _ => {}
                }
            }
            if let StmtKind::Expr(val) = &last.kind {
                return infer_effective_let_type(
                    declared_ty,
                    val,
                    fn_sigs,
                    &arm_vars,
                    layouts,
                    consts,
                );
            }
        }
    }
    declared_ty.clone()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::CodegenWasm;
    use crate::x64::CodegenX64;
    use std::fs;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::Mutex;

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
            is_pub: true,
            crate_name: "main".to_string(),
            name: name.to_string(),
            params,
            ret_ty,
            ret_refinement: None,
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            body,
            span: sp(),
        }
    }

    fn empty_prog(functions: Vec<FnDecl>) -> Program {
        Program {
            imports: Vec::new(),
            uses: Vec::new(),
            consts: Vec::new(),
            resources: Vec::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            type_aliases: Vec::new(),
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
        for chunk in msg.chunks_exact(64) {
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
        let _guard = EXEC_LOCK.lock().unwrap();
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = format!("/tmp/word_codegen_test_{}_{}", std::process::id(), id);
        CodegenX64::compile_to_elf(prog, &path).expect("compile_to_elf failed");
        let output = Command::new(&path).output().expect("failed to execute ELF");
        let _ = std::fs::remove_file(&path);
        let code = output.status.code().unwrap_or(-1);
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        (code, stdout)
    }

    fn run_wasm32(prog: &Program) -> i64 {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = format!("/tmp/word_codegen_test_{}_{}.wasm", std::process::id(), id);
        CodegenWasm::compile_to_wasm(prog, &path).expect("compile_to_wasm failed");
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
        let elf1 = CodegenX64::compile_to_elf_bytes(&prog).unwrap();
        let elf2 = CodegenX64::compile_to_elf_bytes(&prog).unwrap();
        assert!(
            elf1.len() <= 210,
            "Linux PIE ret 42 bloated: {} bytes (must be <= 210)",
            elf1.len()
        );
        assert_eq!(sha256(&elf1), sha256(&elf2), "Linux PIE not bit-identical");

        // WASM32
        let wasm1 = CodegenWasm::compile_to_wasm_bytes(&prog).unwrap();
        let wasm2 = CodegenWasm::compile_to_wasm_bytes(&prog).unwrap();
        assert!(
            wasm1.len() <= 64,
            "WASM32 ret 42 bloated: {} bytes (must be <= 64)",
            wasm1.len()
        );
        assert_eq!(sha256(&wasm1), sha256(&wasm2), "WASM32 not bit-identical");

        // Bare-Metal x64
        let bm1 = CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000).unwrap();
        let bm2 = CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000).unwrap();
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
        assert!(CodegenX64::compile_to_elf_bytes(&ovf).is_err());
        assert!(CodegenWasm::compile_to_wasm_bytes(&ovf).is_err());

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
        assert!(CodegenX64::compile_to_elf_bytes(&shl).is_err());
        assert!(CodegenWasm::compile_to_wasm_bytes(&shl).is_err());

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
        assert!(CodegenX64::compile_to_elf_bytes(&div0).is_err());
        assert!(CodegenWasm::compile_to_wasm_bytes(&div0).is_err());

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
        assert!(CodegenX64::compile_to_elf_bytes(&cyc).is_err());
        assert!(CodegenWasm::compile_to_wasm_bytes(&cyc).is_err());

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
        assert!(CodegenX64::compile_to_elf_bytes(&named_arr).is_err());
        assert!(CodegenWasm::compile_to_wasm_bytes(&named_arr).is_err());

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
        assert!(CodegenX64::compile_to_elf_bytes(&rep_const).is_err());
        assert!(CodegenWasm::compile_to_wasm_bytes(&rep_const).is_err());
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
                    array: "buf".to_string(),
                    index: int(3),
                    value: int(250),
                }),
                st(StmtKind::IndexAssign {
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
                bin(
                    BinOp::Add,
                    field(var("s"), "len"),
                    index(var("s"), int(0)),
                ),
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
                        vec![call("slice.from_str", vec![str_lit("hello")]), int(1), int(4)],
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
                st(StmtKind::Expr(call("mem.free", vec![var("buf"), int(4096)]))),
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
                        value: bin(
                            BinOp::Add,
                            field(field(var("o"), "inner"), "x"),
                            int(5),
                        ),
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
                            name: "Outer".to_string(),
                            fields: vec![(
                                "inner".to_string(),
                                ex(ExprKind::StructLit {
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
                    // Call helper taking Outer by pointer (mutates o.inner.x: 10 -> 15)
                    st(StmtKind::Expr(call("bump", vec![var("o")]))),
                    // Match explicit enum discriminant (Status::NotFound = 104, Status::Err = -5)
                    st(StmtKind::Let {
                        name: "e".to_string(),
                        ownership: Ownership::Copy,
                        ty: Type::Enum("Status".to_string()),
                        refinement: None,
                        value: ex(ExprKind::EnumVariant {
                            enum_name: "Status".to_string(),
                            variant: "NotFound".to_string(),
                            payload: None,
                        }),
                    }),
                    // o.inner.x (15) + o.inner.tag (9) + o.label.len (2) + o.buf[3] (2) + (e - 100 = 4) + Status::Err (-5)
                    // = 15 + 9 + 2 + 2 + 4 - 5 = 27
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
            is_pub: true,
            crate_name: "main".to_string(),
            name: "Inner".to_string(),
            fields: vec![("x".to_string(), Type::I64), ("tag".to_string(), Type::U8)],
            defaults: vec![Some(int(10)), Some(int(7))],
            span: sp(),
        });

        prog.structs.push(StructDecl {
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
            let res = CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000);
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
        let raw = CodegenX64::compile_to_baremetal_bytes(&ok_prog, 0x100000).unwrap();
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
        let tokens = word_ast::lexer::tokenize(src).expect("tokenize");
        let mut parser = word_ast::parser::Parser::new(tokens);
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
        let pe = crate::pe64::compile_to_pe64_bytes(&prog).expect("PE64 LetMatch compile failed");
        assert_eq!(&pe[0..2], b"MZ");
        let arm_elf = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("AArch64 ELF64 LetMatch compile failed");
        assert_eq!(&arm_elf[0..4], b"\x7fELF");
        let mac = crate::macho64::compile_to_macho_arm64_bytes(
            &prog,
            crate::macho64::ApplePlatform::MacOS,
        )
        .expect("Mach-O macOS LetMatch compile failed");
        assert_eq!(u32::from_le_bytes(mac[0..4].try_into().unwrap()), 0xFEED_FACF);
        let ios = crate::macho64::compile_to_macho_arm64_bytes(
            &prog,
            crate::macho64::ApplePlatform::IOS,
        )
        .expect("Mach-O iOS LetMatch compile failed");
        assert_eq!(u32::from_le_bytes(ios[0..4].try_into().unwrap()), 0xFEED_FACF);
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
        assert_eq!(stdout, "42", "io.print_i64 must print '42' without trailing newline");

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
        let arm_bytes = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("aarch64 io.print_i64 compile failed");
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

        let elf_x64 = CodegenX64::compile_to_elf_bytes(&prog).unwrap();
        let elf_arm64 = crate::aarch64::compile_to_elf_arm64_bytes(&prog).unwrap();
        let wasm = CodegenWasm::compile_to_wasm_bytes(&prog).unwrap();
        let bare = CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000).unwrap();
        let pe = crate::pe64::compile_to_pe64_bytes(&prog).unwrap();
        let macho = crate::macho64::compile_to_macho_arm64_bytes(
            &prog,
            crate::macho64::ApplePlatform::MacOS,
        )
        .unwrap();

        assert!(elf_x64.len() <= 206, "Linux x64 PIE: {} > 206 B", elf_x64.len());
        assert!(elf_arm64.len() <= 196, "ARM64 ELF64: {} > 196 B", elf_arm64.len());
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

        assert_eq!(run_linux_x64(&prog).0, 77, "Linux x64 untyped let inference mismatch");
        assert_eq!(run_wasm32(&prog), 77, "WASM32 untyped let inference mismatch");

        let pe = crate::pe64::compile_to_pe64_bytes(&prog).expect("PE64 compile failed");
        assert_eq!(&pe[0..2], b"MZ");
        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog).expect("ARM64 compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
        let mac = crate::macho64::compile_to_macho_arm64_bytes(
            &prog,
            crate::macho64::ApplePlatform::MacOS,
        )
        .expect("Mach-O compile failed");
        assert_eq!(u32::from_le_bytes(mac[0..4].try_into().unwrap()), 0xFEED_FACF);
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

        assert_eq!(run_linux_x64(&prog).0, 186, "Linux x64 payload union execution mismatch");
        assert_eq!(run_wasm32(&prog), 186, "WASM32 payload union execution mismatch");

        let pe = crate::pe64::compile_to_pe64_bytes(&prog).expect("PE64 payload union compile failed");
        assert_eq!(&pe[0..2], b"MZ");
        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("ARM64 payload union compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
        let mac = crate::macho64::compile_to_macho_arm64_bytes(
            &prog,
            crate::macho64::ApplePlatform::MacOS,
        )
        .expect("Mach-O payload union compile failed");
        assert_eq!(u32::from_le_bytes(mac[0..4].try_into().unwrap()), 0xFEED_FACF);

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
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only", &c_path])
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
                let wfd = fs.open("{path}", 577, 420);
                if wfd < 0 {{ ret 1; }}
                let nw = fs.write(wfd, "HELLO_WORD");
                let c1 = fs.close(wfd);
                if nw != 10 || c1 != 0 {{ ret 2; }}

                // O_RDONLY = 0
                let rfd = fs.open("{path}", 0, 0);
                if rfd < 0 {{ ret 3; }}
                let buf: [u8; 32] = [0; 32];
                let out = slice.from_array(buf, 0, 32);
                let nr = fs.read(rfd, out);
                let c2 = fs.close(rfd);
                if nr != 10 || c2 != 0 {{ ret 4; }}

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

        let (code, _) = run_linux_x64(&prog);
        let _ = fs::remove_file(&tmp_file);
        assert_eq!(code, 42, "POSIX fs.open/write/read/close round-trip failed");

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("ARM64 POSIX fs compile failed");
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

        let (code, _) = run_linux_x64(&prog);
        assert_eq!(code, 7, "os.exec_sh('exit 7') must return 7");

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("ARM64 os.exec_sh compile failed");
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
                let lfd = net.tcp_listen({port});
                if lfd < 0 {{ ret 1; }}
                // 127.0.0.1 packed host-order = (127 << 24) | 1 = 2130706433
                let cfd = net.tcp_connect(2130706433, {port});
                if cfd < 0 {{
                    net.close(lfd);
                    ret 2;
                }}
                let sfd = net.tcp_accept(lfd);
                if sfd < 0 {{
                    net.close(cfd);
                    net.close(lfd);
                    ret 3;
                }}
                let sent = net.send(cfd, "PING");
                let buf: [u8; 16] = [0; 16];
                let rslice = slice.from_array(buf, 0, 16);
                let recvd = net.recv(sfd, rslice);
                net.close(cfd);
                net.close(sfd);
                net.close(lfd);
                if sent != 4 || recvd != 4 {{ ret 4; }}
                // 'P'=80, 'I'=73, 'N'=78, 'G'=71
                if buf[0] != 80 || buf[1] != 73 || buf[2] != 78 || buf[3] != 71 {{ ret 5; }}
                ret 55;
            }}
        "#,
            port = port
        );
        let prog = parse_word(&src);

        let (code, _) = run_linux_x64(&prog);
        assert_eq!(code, 55, "POSIX loopback TCP listen/connect/accept/send/recv/close failed");

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("ARM64 POSIX TCP compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
    }

    #[test]
    fn test_posix_syscalls_fail_closed_on_non_linux_targets() {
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
            assert!(
                CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000).is_err(),
                "baremetal-x64 must reject '{}'",
                callee
            );
            assert!(
                CodegenWasm::compile_to_wasm_bytes(&prog).is_err(),
                "wasm32 must reject '{}'",
                callee
            );
            assert!(
                crate::pe64::compile_to_pe64_bytes(&prog).is_err(),
                "pe64 must reject '{}'",
                callee
            );
            assert!(
                crate::macho64::compile_to_macho_arm64_bytes(
                    &prog,
                    crate::macho64::ApplePlatform::MacOS
                )
                .is_err(),
                "macho64-macos must reject '{}'",
                callee
            );
            assert!(
                crate::macho64::compile_to_macho_arm64_bytes(
                    &prog,
                    crate::macho64::ApplePlatform::IOS
                )
                .is_err(),
                "macho64-ios must reject '{}'",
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
        assert_eq!(empty_layout.size, 1, "Empty struct must have size 1 to match C11");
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
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only", &c_path])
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

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("aarch64 LetMatch shadowing compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");

        let pe = crate::pe64::compile_to_pe64_bytes(&prog)
            .expect("pe64 LetMatch shadowing compile failed");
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
        assert_eq!(x64_code, 95, "x64 aggregate self-assignment aliasing failed");

        let wasm_res = run_wasm32(&prog);
        assert_eq!(wasm_res, 95, "wasm32 aggregate self-assignment aliasing failed");

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("aarch64 aggregate self-assignment compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");

        let pe = crate::pe64::compile_to_pe64_bytes(&prog)
            .expect("pe64 aggregate self-assignment compile failed");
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
                let too_long_open = fs.open("{long}", 0, 0);
                if too_long_open != -36 {{ ret 2; }}
                let too_long_exec = os.exec_sh("{long}");
                if too_long_exec != -7 {{ ret 3; }}
                ret 137;
            }}
        "#,
            long = long_4096
        );
        let prog = parse_word(&src);

        let (x64_code, _) = run_linux_x64(&prog);
        assert_eq!(
            x64_code, 137,
            "os.exec_sh signal 137 or >4095B fail-closed check failed"
        );

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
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

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("aarch64 untyped str leaf fn compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");

        let pe = crate::pe64::compile_to_pe64_bytes(&prog)
            .expect("pe64 untyped str leaf fn compile failed");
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
        assert_eq!(x64_code, 15, "Linux x64 shadow aggregate-to-scalar LetMatch mismatch");

        let wasm_res = run_wasm32(&prog);
        assert_eq!(wasm_res, 15, "WASM32 shadow aggregate-to-scalar LetMatch mismatch");

        let pe = crate::pe64::compile_to_pe64_bytes(&prog)
            .expect("PE64 shadow aggregate-to-scalar LetMatch compile failed");
        assert_eq!(&pe[0..2], b"MZ");

        let arm = crate::aarch64::compile_to_elf_arm64_bytes(&prog)
            .expect("AArch64 shadow aggregate-to-scalar LetMatch compile failed");
        assert_eq!(&arm[0..4], b"\x7fELF");
    }
}




