use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;

use crate::ir::{IrLiteral, IrType, MemWidth};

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
        Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _) | Type::Struct(_) => {
            IrType::Ptr
        }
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
    pub arrays: BTreeMap<String, IrLiteral>,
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
    Array(Type, IrLiteral),
    Int(i128),
    Bool(bool),
    Str(String),
    Float(ConstFloat),
}

#[derive(Debug, Clone, Copy)]
enum ConstFloat {
    Literal(f64),
    F32(f32),
    F64(f64),
}

impl ConstFloat {
    fn to_f32(self) -> f32 {
        match self {
            ConstFloat::F32(f) => f,
            ConstFloat::Literal(f) | ConstFloat::F64(f) => f as f32,
        }
    }

    fn to_f64(self) -> f64 {
        match self {
            ConstFloat::F32(f) => f64::from(f),
            ConstFloat::Literal(f) | ConstFloat::F64(f) => f,
        }
    }

    fn convert(self, ty: &Type) -> Self {
        if *ty == Type::F32 {
            ConstFloat::F32(self.to_f32())
        } else {
            ConstFloat::F64(self.to_f64())
        }
    }

    fn negate(self) -> Self {
        match self {
            ConstFloat::Literal(f) => ConstFloat::Literal(-f),
            ConstFloat::F32(f) => ConstFloat::F32(-f),
            ConstFloat::F64(f) => ConstFloat::F64(-f),
        }
    }
}

impl ConstVal {
    fn as_int(&self) -> Result<i128, String> {
        match self {
            ConstVal::Int(v) => Ok(*v),
            ConstVal::Bool(b) => Ok(i128::from(*b)),
            ConstVal::Array(..) => Err("codegen: cannot use array const as integer".to_string()),
            ConstVal::Str(_) => Err("codegen: cannot use string const as integer".to_string()),
            ConstVal::Float(_) => Err("codegen: cannot use float const as integer".to_string()),
        }
    }

    fn as_f32(&self) -> Result<f32, String> {
        match self {
            ConstVal::Float(f) => Ok(f.to_f32()),
            ConstVal::Int(v) => Ok(*v as f32),
            _ => Err("codegen: expected a numeric const".to_string()),
        }
    }

    fn as_f64(&self) -> Result<f64, String> {
        match self {
            ConstVal::Float(f) => Ok(f.to_f64()),
            ConstVal::Int(v) => Ok(*v as f64),
            _ => Err("codegen: expected a numeric const".to_string()),
        }
    }
}

fn fold_float_op<T>(op: BinOp, a: T, b: T, typed: fn(T) -> ConstFloat) -> Option<ConstVal>
where
    T: PartialOrd
        + std::ops::Add<Output = T>
        + std::ops::Sub<Output = T>
        + std::ops::Mul<Output = T>
        + std::ops::Div<Output = T>,
{
    Some(match op {
        BinOp::Add => ConstVal::Float(typed(a + b)),
        BinOp::Sub => ConstVal::Float(typed(a - b)),
        BinOp::Mul => ConstVal::Float(typed(a * b)),
        BinOp::Div => ConstVal::Float(typed(a / b)),
        BinOp::Eq => ConstVal::Bool(a == b),
        BinOp::Ne => ConstVal::Bool(a != b),
        BinOp::Lt => ConstVal::Bool(a < b),
        BinOp::Le => ConstVal::Bool(a <= b),
        BinOp::Gt => ConstVal::Bool(a > b),
        BinOp::Ge => ConstVal::Bool(a >= b),
        _ => return None,
    })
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
    let proofs: BTreeSet<_> = program
        .functions
        .iter()
        .filter(|f| f.is_proof())
        .map(|f| f.name.as_str())
        .collect();
    for f in program.functions.iter().filter(|f| !f.is_proof()) {
        for p in &f.params {
            validate_type(&p.ty)?;
        }
        validate_type(&f.ret_ty)?;
        validate_stmts(&f.body, &proofs)?;
    }
    for f in &program.extern_fns {
        for p in &f.params {
            validate_type(&p.ty)?;
        }
        validate_type(&f.ret_ty)?;
    }
    for d in &program.drops {
        validate_stmts(&d.body, &proofs)?;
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

fn validate_stmts(stmts: &[Stmt], proofs: &BTreeSet<&str>) -> Result<(), String> {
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
                    validate_stmts(&a.body, proofs)?;
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                validate_expr(value)?;
            }
            StmtKind::IndexAssign { index, value, .. }
            | StmtKind::PlaceAssign {
                target: index,
                value,
            } => {
                validate_expr(index)?;
                validate_expr(value)?;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                validate_expr(cond)?;
                validate_stmts(then_body, proofs)?;
                validate_stmts(else_body, proofs)?;
            }
            StmtKind::Match { scrutinee, arms } => {
                validate_expr(scrutinee)?;
                for a in arms {
                    if let Some(p) = &a.pattern {
                        validate_expr(p)?;
                    }
                    validate_stmts(&a.body, proofs)?;
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                validate_stmts(test_prefix, proofs)?;
                validate_expr(cond)?;
                validate_stmts(body, proofs)?;
            }
            StmtKind::Expr(Expr {
                kind: ExprKind::Call { callee, .. },
                ..
            }) if callee == "assert" || proofs.contains(callee.as_str()) => {}
            StmtKind::Return(e) | StmtKind::Expr(e) => validate_expr(e)?,
            StmtKind::GhostLet { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
    Ok(())
}

fn validate_expr(expr: &Expr) -> Result<(), String> {
    match &expr.kind {
        ExprKind::SpecInt(n) if n.0 > i128::from(i64::MAX) && u64::try_from(n.0).is_ok() => Ok(()),
        ExprKind::Quantifier { .. } | ExprKind::SpecInt(_) | ExprKind::RefSubject(_) => {
            Err(format!(
                "codegen: refinement expression used as a runtime value at {}:{}",
                expr.span.line, expr.span.col
            ))
        }
        ExprKind::Try(_) => Err(format!(
            "codegen: unexpanded Try (`?`) at line {}:{}",
            expr.span.line, expr.span.col
        )),
        ExprKind::Closure(_)
        | ExprKind::MethodCall { .. }
        | ExprKind::IfExpr { .. }
        | ExprKind::MatchExpr { .. } => Err(format!(
            "codegen: unresolved surface expression at line {}:{}",
            expr.span.line, expr.span.col
        )),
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
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => {
            validate_builtin_call(callee, args, type_args)?;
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
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => Ok(()),
    }
}

enum BuiltinRet {
    Fixed,
    SameAsFirst,
    ElemOfFirst,
    SliceOfFirstElem,
    TypeArg,
    SliceOfTypeArg,
}

fn builtin_ret(callee: &str) -> Option<BuiltinRet> {
    Some(match callee {
        "math.sqrt_f64" | "bits.popcount" | "bits.clz" | "bits.ctz" => BuiltinRet::Fixed,
        "io.stdin"
        | "io.read"
        | "io.read_line"
        | "time.sleep_ms"
        | "os.cwd"
        | "fs.stat"
        | "fs.read_dir"
        | "fs.remove_file"
        | "fs.seek"
        | "net.set_read_timeout"
        | "net.set_write_timeout"
        | "net.poll_readable"
        | "mem.try_alloc" => BuiltinRet::Fixed,
        "io.write_str" | "io.write_slice" | "io.write" | "io.print" | "io.println"
        | "fmt.float_byte" | "io.print_i64" | "clock.now_ns" | "hw.in" | "hw.mmio_read64"
        | "hw.rdtsc" | "slice.len" | "slice.ptr" | "slice.load_i64" | "str.ptr" | "str.len"
        | "mem.alloc" | "mem.realloc" | "mem.load_i64" | "mem.load_u64" | "mem.size_of"
        | "atomic.load" | "atomic.cas" | "atomic.fetch_add" | "thread.join" | "thread.wait"
        | "os.argc" | "os.env_len" | "os.exec_sh" | "os.syscall6" | "fs.read" | "fs.write"
        | "fs.close" | "net.send" | "net.recv" | "net.close" => BuiltinRet::Fixed,
        "slice.load_u8" | "mem.load_u8" => BuiltinRet::Fixed,
        "hw.out" | "hw.mmio_write64" | "slice.set" | "slice.store_u8" | "slice.store_i64"
        | "mem.free" | "mem.store_u8" | "mem.store_i64" | "mem.store_u64" | "mem.put"
        | "mem.move_bytes" | "rt.trap" | "atomic.store" | "sync.wait" | "sync.wake_one"
        | "os.exit" => BuiltinRet::Fixed,
        "slice.from_buf" | "slice.from_str" | "os.argv" | "os.env" => BuiltinRet::Fixed,
        "slice.sub" | "slice.subslice" => BuiltinRet::SameAsFirst,
        "slice.get" => BuiltinRet::ElemOfFirst,
        "slice.from_array" => BuiltinRet::SliceOfFirstElem,
        "mem.take" | "mem.copy" | "mem.place" => BuiltinRet::TypeArg,
        "mem.slice" => BuiltinRet::SliceOfTypeArg,
        "thread.spawn" => BuiltinRet::Fixed,
        "fs.open" => BuiltinRet::Fixed,
        "net.tcp_listen" => BuiltinRet::Fixed,
        "net.tcp_accept" | "net.tcp_connect" => BuiltinRet::Fixed,
        _ => return None,
    })
}

fn validate_builtin_call(callee: &str, args: &[Expr], type_args: &[Type]) -> Result<(), String> {
    if !callee.contains('.') {
        return Ok(());
    }
    let complete = match builtin_ret(callee) {
        None => {
            return Err(format!(
                "codegen: E_UNKNOWN_FN: builtin '{}' has no known result type",
                callee
            ))
        }
        Some(BuiltinRet::Fixed) => true,
        Some(BuiltinRet::TypeArg | BuiltinRet::SliceOfTypeArg) => type_args.len() == 1,
        Some(_) => !args.is_empty(),
    };
    if complete {
        Ok(())
    } else {
        Err(format!(
            "codegen: E_ARITY_MISMATCH: cannot type builtin '{}' without its argument",
            callee
        ))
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
                env.floats
                    .insert(c.name.clone(), u64::from(f.to_f32().to_bits()));
            }
            (Type::F64, ConstVal::Float(f)) => {
                env.floats.insert(c.name.clone(), f.to_f64().to_bits());
            }
            (_, ConstVal::Float(_)) => {
                return Err(format!(
                    "codegen: float value for non-float const '{}'",
                    c.name
                ));
            }
            (_, ConstVal::Array(_, data)) => {
                env.arrays.insert(c.name.clone(), data.clone());
            }
            (_, ConstVal::Str(s)) => {
                env.strs.insert(c.name.clone(), s.clone());
            }
            (_, ConstVal::Int(n)) => {
                env.ints.insert(c.name.clone(), *n as i64);
            }
            (_, ConstVal::Bool(b)) => {
                env.bools.insert(c.name.clone(), *b);
            }
        }
    }
    Ok(env)
}

fn check_const_value(
    decl: &ConstDecl,
    expected: &Type,
    val: &ConstVal,
    enums: &BTreeMap<String, BTreeMap<String, i64>>,
) -> Result<(), String> {
    let ok = match (expected, val) {
        (Type::Array(..), ConstVal::Array(ty, _)) => expected == ty,
        (Type::Bool, ConstVal::Bool(_)) => true,
        (ty, ConstVal::Float(_)) => ty.is_float(),
        (Type::Enum(name), ConstVal::Int(n)) => enums
            .get(name)
            .is_some_and(|m| m.values().any(|d| i128::from(*d) == *n)),
        (ty, ConstVal::Int(n)) => match ty.int_bounds() {
            Some((lo, hi)) if (lo..=hi).contains(n) => true,
            Some(_) => {
                return Err(format!(
                    "codegen: const '{}' of type {} out of range: {}",
                    decl.name,
                    ty.display(),
                    n
                ))
            }
            None => false,
        },
        (Type::Slice(elem), ConstVal::Str(_)) => **elem == Type::U8,
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        Err(format!(
            "codegen: const '{}' initializer does not match declared type {}",
            decl.name,
            expected.display()
        ))
    }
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
    let mut eval = ConstEval {
        owner: decl,
        expected: &decl.ty,
        decls,
        enums,
        resolved,
        visiting,
    };
    let val = eval.expr(&decl.value)?;
    check_const_value(decl, &decl.ty, &val, enums)?;
    let val = match val {
        ConstVal::Float(f) => ConstVal::Float(f.convert(&decl.ty)),
        other => other,
    };
    visiting.remove(name);
    resolved.insert(name.to_string(), val.clone());
    Ok(val)
}

struct ConstEval<'a, 'b> {
    owner: &'a ConstDecl,
    expected: &'a Type,
    decls: &'b BTreeMap<String, &'a ConstDecl>,
    enums: &'b BTreeMap<String, BTreeMap<String, i64>>,
    resolved: &'b mut BTreeMap<String, ConstVal>,
    visiting: &'b mut BTreeSet<String>,
}

impl ConstEval<'_, '_> {
    fn owner_is_unsigned64(&self) -> bool {
        self.expected
            .int_bounds()
            .is_some_and(|(_, hi)| hi > i128::from(i64::MAX))
    }

    fn bounded(&self, v: Option<i128>, what: &str) -> Result<ConstVal, String> {
        let hi = self
            .expected
            .int_bounds()
            .map_or(i128::from(i64::MAX), |(_, hi)| hi.max(i128::from(i64::MAX)));
        v.filter(|v| (i128::from(i64::MIN)..=hi).contains(v))
            .map(ConstVal::Int)
            .ok_or_else(|| {
                format!(
                    "codegen: integer overflow in const {} while evaluating '{}'",
                    what, self.owner.name
                )
            })
    }

    fn wrapped(&self, bits: u64) -> ConstVal {
        ConstVal::Int(if self.owner_is_unsigned64() {
            i128::from(bits)
        } else {
            i128::from(bits as i64)
        })
    }

    fn array(&mut self, items: &[Expr]) -> Result<ConstVal, String> {
        let Type::Array(elem, count) = self.expected else {
            return Err(format!(
                "codegen: unexpected array initializer in '{}'",
                self.owner.name
            ));
        };
        if *count != items.len() {
            return Err(format!(
                "codegen: const '{}' needs {count} elements, got {}",
                self.owner.name,
                items.len()
            ));
        }
        let mut bytes = Vec::new();
        let mut eval = ConstEval {
            expected: elem,
            owner: self.owner,
            decls: self.decls,
            enums: self.enums,
            resolved: self.resolved,
            visiting: self.visiting,
        };
        for item in items {
            let val = eval.expr(item)?;
            check_const_value(self.owner, elem, &val, self.enums)?;
            match val {
                ConstVal::Int(n) => {
                    bytes.extend_from_slice(&n.to_le_bytes()[..mem_width_of(elem).bytes()])
                }
                ConstVal::Bool(b) => bytes.extend(i64::from(b).to_le_bytes()),
                ConstVal::Float(f) if **elem == Type::F32 => bytes.extend(f.to_f32().to_le_bytes()),
                ConstVal::Float(f) => bytes.extend(f.to_f64().to_le_bytes()),
                ConstVal::Array(_, data) => bytes.extend_from_slice(data.as_bytes()),
                ConstVal::Str(_) => {
                    return Err("codegen: a const array cannot store a slice pointer".into())
                }
            }
        }
        Ok(ConstVal::Array(
            self.expected.clone(),
            IrLiteral(bytes.into()),
        ))
    }

    fn expr(&mut self, e: &Expr) -> Result<ConstVal, String> {
        match &e.kind {
            ExprKind::ArrayLit(items) => self.array(items),
            ExprKind::SpecInt(n) if n.0 > i128::from(i64::MAX) && u64::try_from(n.0).is_ok() => {
                Ok(ConstVal::Int(n.0))
            }
            ExprKind::Float(bits) => {
                Ok(ConstVal::Float(ConstFloat::Literal(f64::from_bits(*bits))))
            }
            ExprKind::Cast(x, to) => {
                let v = self.expr(x)?;
                self.cast(v, to)
            }
            ExprKind::Int(n) => Ok(ConstVal::Int(i128::from(*n))),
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
                let v = self
                    .enums
                    .get(enum_name)
                    .and_then(|m| m.get(variant))
                    .copied()
                    .ok_or_else(|| {
                        format!(
                            "codegen: unknown scalar enum variant {}::{}",
                            enum_name, variant
                        )
                    })?;
                Ok(ConstVal::Int(i128::from(v)))
            }
            ExprKind::Var(name) => {
                resolve_const_decl(name, self.decls, self.enums, self.resolved, self.visiting)
            }
            ExprKind::UnOp(UnOp::Neg, x) => match self.expr(x)? {
                ConstVal::Float(f) => Ok(ConstVal::Float(f.negate())),
                ConstVal::Int(n) => self.bounded(n.checked_neg(), "negation"),
                _ => Err("codegen: cannot apply '-' to this const".to_string()),
            },
            ExprKind::UnOp(UnOp::Not, x) => match self.expr(x)? {
                ConstVal::Bool(b) => Ok(ConstVal::Bool(!b)),
                _ => Err("codegen: '!' needs a bool const".to_string()),
            },
            ExprKind::BinOp(op, l, r) => {
                let lv = self.expr(l)?;
                let rv = self.expr(r)?;
                self.binop(*op, l, lv, rv)
            }
            ExprKind::Call { callee, args, .. }
                if args.len() == 1
                    && matches!(callee.as_str(), "bits_i64_to_u64" | "bits_u64_to_i64") =>
            {
                let ConstVal::Int(n) = self.expr(&args[0])? else {
                    return Err(format!("codegen: {callee} requires an integer"));
                };
                let bits = if callee == "bits_i64_to_u64" {
                    i64::try_from(n).map(|n| i128::from(n as u64))
                } else {
                    u64::try_from(n).map(|n| i128::from(n as i64))
                };
                bits.map(ConstVal::Int)
                    .map_err(|_| format!("codegen: {callee} argument out of range"))
            }
            ExprKind::Call { callee, args, .. } if args.len() == 2 => {
                let a = self.expr(&args[0])?.as_int()?;
                let b = self.expr(&args[1])?.as_int()?;
                match callee.as_str() {
                    "min" => Ok(ConstVal::Int(a.min(b))),
                    "max" => Ok(ConstVal::Int(a.max(b))),
                    "sat_sub" => self.bounded(a.checked_sub(b).map(|v| v.max(0)), "sat_sub"),
                    "wrapping_add" => Ok(self.wrapped((a as u64).wrapping_add(b as u64))),
                    "wrapping_sub" => Ok(self.wrapped((a as u64).wrapping_sub(b as u64))),
                    "wrapping_mul" => Ok(self.wrapped((a as u64).wrapping_mul(b as u64))),
                    _ => Err(format!(
                        "codegen: non-const call '{}' in const expr",
                        callee
                    )),
                }
            }
            ExprKind::Call { callee, args, .. } if callee == "str.len" && args.len() == 1 => {
                match self.expr(&args[0])? {
                    ConstVal::Str(s) => Ok(ConstVal::Int(s.len() as i128)),
                    _ => Err("codegen: str.len expects a string constant".to_string()),
                }
            }
            _ => Err(format!("codegen: non-const expression '{}'", e.to_source())),
        }
    }

    fn cast(&self, v: ConstVal, to: &Type) -> Result<ConstVal, String> {
        if to.is_float() {
            if matches!(v, ConstVal::Bool(_)) {
                return Err("codegen: cannot cast a bool const to a float".to_string());
            }
            return Ok(ConstVal::Float(if *to == Type::F32 {
                ConstFloat::F32(v.as_f32()?)
            } else {
                ConstFloat::F64(v.as_f64()?)
            }));
        }
        let Some((lo, hi)) = to.int_bounds() else {
            return Err(format!(
                "codegen: unsupported const cast to {}",
                to.display()
            ));
        };
        let out_of_range = |value: &dyn std::fmt::Display| {
            format!(
                "codegen: const cast of {value} to {} is out of range",
                to.display()
            )
        };
        if let ConstVal::Float(f) = v {
            let value = f.to_f64();
            let trunc = value.trunc();
            if value.is_finite() && trunc >= lo as f64 && trunc < (hi + 1) as f64 {
                return Ok(ConstVal::Int(trunc as i128));
            }
            return Err(out_of_range(&value));
        }
        let n = v.as_int()?;
        (lo..=hi)
            .contains(&n)
            .then_some(ConstVal::Int(n))
            .ok_or_else(|| out_of_range(&n))
    }

    fn binop(&self, op: BinOp, lhs: &Expr, lv: ConstVal, rv: ConstVal) -> Result<ConstVal, String> {
        let invalid = || {
            Err(format!(
                "codegen: operator '{}' is not valid for these const operands",
                op.sym()
            ))
        };
        match (lv, rv) {
            (lv @ ConstVal::Float(_), rv) | (lv, rv @ ConstVal::Float(_)) => {
                let has = |ty: fn(&ConstFloat) -> bool| {
                    [&lv, &rv]
                        .into_iter()
                        .any(|v| matches!(v, ConstVal::Float(f) if ty(f)))
                };
                let folded = if has(|f| matches!(f, ConstFloat::F64(_))) {
                    fold_float_op(op, lv.as_f64()?, rv.as_f64()?, ConstFloat::F64)
                } else if has(|f| matches!(f, ConstFloat::F32(_))) {
                    fold_float_op(op, lv.as_f32()?, rv.as_f32()?, ConstFloat::F32)
                } else {
                    fold_float_op(op, lv.as_f64()?, rv.as_f64()?, ConstFloat::Literal)
                };
                folded.map_or_else(invalid, Ok)
            }
            (ConstVal::Bool(a), ConstVal::Bool(b)) => Ok(ConstVal::Bool(match op {
                BinOp::And => a && b,
                BinOp::Or => a || b,
                BinOp::Eq => a == b,
                BinOp::Ne => a != b,
                _ => return invalid(),
            })),
            (ConstVal::Int(a), ConstVal::Int(b)) => {
                let lookup = |name: &str| self.decls.get(name).map(|decl| decl.ty.clone());
                match op {
                    BinOp::Add => self.bounded(a.checked_add(b), "addition"),
                    BinOp::Sub => self.bounded(a.checked_sub(b), "subtraction"),
                    BinOp::Mul => self.bounded(a.checked_mul(b), "multiplication"),
                    BinOp::Div | BinOp::Mod if b == 0 => {
                        Err("codegen: division by zero in const".to_string())
                    }
                    BinOp::Div => self.bounded(a.checked_div(b), "division"),
                    BinOp::Mod => self.bounded(a.checked_rem(b), "modulo"),
                    BinOp::BitAnd => Ok(ConstVal::Int(a & b)),
                    BinOp::BitOr => Ok(ConstVal::Int(a | b)),
                    BinOp::BitXor => Ok(ConstVal::Int(a ^ b)),
                    BinOp::Shl | BinOp::Shr => const_shift(op, lhs, a, b, self.expected, lookup)
                        .map(ConstVal::Int)
                        .map_err(|_| format!("codegen: const shift out of range: {b}")),
                    BinOp::Eq => Ok(ConstVal::Bool(a == b)),
                    BinOp::Ne => Ok(ConstVal::Bool(a != b)),
                    BinOp::Lt => Ok(ConstVal::Bool(a < b)),
                    BinOp::Le => Ok(ConstVal::Bool(a <= b)),
                    BinOp::Gt => Ok(ConstVal::Bool(a > b)),
                    BinOp::Ge => Ok(ConstVal::Bool(a >= b)),
                    BinOp::And | BinOp::Or => invalid(),
                }
            }
            _ => invalid(),
        }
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
            a.checked_shr(b as u32)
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
            None => consts.get_i64(name).filter(|v| {
                *v >= 0 || !matches!(consts.types.get(name), Some(Type::U64 | Type::Usize))
            }),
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
    unresolved_enums: BTreeSet<String>,
    pub enums: BTreeMap<String, EnumLayout>, // ONLY payload enums (`has_payloads() == true`)
}

const MAX_TYPE_NESTING: usize = 256;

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
        let (layouts, error) = Self::collect_layouts(program, false);
        error.map_or(Ok(layouts), Err)
    }

    pub fn for_verification(program: &Program) -> Self {
        Self::collect_layouts(program, true).0
    }

    fn collect_layouts(program: &Program, partial: bool) -> (Self, Option<String>) {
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
        let mut layouts = Self {
            struct_decls,
            unresolved_enums: enum_decls
                .values()
                .filter(|e| e.has_payloads())
                .map(|e| e.name.clone())
                .collect(),
            ..Self::default()
        };
        let mut visiting = BTreeSet::new();
        for s in program.structs.iter().filter(|s| s.type_params.is_empty()) {
            if let Err(error) = Self::compute_struct(
                &s.name,
                &layouts.struct_decls,
                &enum_decls,
                &mut layouts.structs,
                &mut layouts.enums,
                &mut visiting,
            ) {
                if !partial {
                    return (layouts, Some(error));
                }
                visiting.clear();
            }
        }
        for e in enum_decls
            .values()
            .filter(|e| e.has_payloads() && e.type_params.is_empty())
        {
            match Self::compute_enum(
                &e.name,
                &layouts.struct_decls,
                &enum_decls,
                &mut layouts.structs,
                &mut layouts.enums,
                &mut visiting,
            ) {
                Ok(_) => {
                    layouts.unresolved_enums.remove(&e.name);
                }
                Err(error) if !partial => return (layouts, Some(error)),
                Err(_) => visiting.clear(),
            }
        }
        (layouts, None)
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

    fn enter_type(
        kind: &str,
        name: &str,
        visiting: &mut BTreeSet<String>,
    ) -> Result<String, String> {
        let key = format!("{}:{}", kind, name);
        if visiting.contains(&key) {
            return Err(format!(
                "codegen: cyclic {} definition '{}': a type cannot contain itself by value (infinite size)",
                kind, name
            ));
        }
        if visiting.len() >= MAX_TYPE_NESTING {
            return Err(format!(
                "codegen: {} '{}' is nested by value more than {} levels deep",
                kind, name, MAX_TYPE_NESTING
            ));
        }
        visiting.insert(key.clone());
        Ok(key)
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
        let visit_key = Self::enter_type("struct", name, visiting)?;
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
        let visit_key = Self::enter_type("enum", name, visiting)?;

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
        Self::size_align_with(ty, &mut |ty| match ty {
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
            _ => unreachable!(),
        })
    }

    fn size_align_with(
        ty: &Type,
        resolve: &mut impl FnMut(&Type) -> Result<(i32, i32), String>,
    ) -> Result<(i32, i32), String> {
        if let Some(size) = scalar_size(ty) {
            return Ok((size, size));
        }
        match ty {
            Type::Enum(_) | Type::Struct(_) => resolve(ty),
            Type::Generic { name, args } if tuple_arity(name) == Some(args.len()) => {
                let mut offset = 0;
                let mut align = 1;
                for arg in args {
                    let (size, field_align) = Self::size_align_with(arg, resolve)?;
                    align = align.max(field_align);
                    offset = align_up_i32(offset, field_align)?
                        .checked_add(size)
                        .ok_or_else(|| "codegen: tuple size overflow".to_owned())?;
                }
                Ok((align_up_i32(offset, align)?, align))
            }
            Type::Slice(_) => Ok((16, 8)),
            Type::NamedArray(_, name) => Err(format!(
                "codegen: unresolved NamedArray length constant '{}'",
                name
            )),
            Type::Array(elem, n) => {
                let (esize, ealign) = Self::size_align_with(elem, resolve)?;
                let n_i32 = i32::try_from(*n)
                    .map_err(|_| "codegen: array length exceeds i32::MAX".to_string())?;
                let total = esize
                    .checked_mul(n_i32)
                    .ok_or_else(|| "codegen: array byte size overflow".to_string())?;
                Ok((total, ealign))
            }
            _ => Err(format!("codegen: unsupported type '{}'", ty.display())),
        }
    }

    pub fn type_size_align(&self, ty: &Type) -> Result<(i32, i32), String> {
        Self::size_align_with(ty, &mut |ty| match ty {
            Type::Enum(name) if self.unresolved_enums.contains(name) => {
                Err(format!("codegen: unresolved enum layout '{name}'"))
            }
            Type::Enum(name) => Ok(self
                .enums
                .get(name)
                .map_or((8, 8), |l| (l.total_size, l.align))),
            Type::Struct(name) => self
                .structs
                .get(name)
                .map(|l| (l.size, l.align))
                .ok_or_else(|| format!("codegen: unknown struct '{name}'")),
            _ => unreachable!(),
        })
    }

    pub fn type_size(&self, ty: &Type) -> Result<i32, String> {
        self.type_size_align(ty).map(|(size, _)| size)
    }

    /// `mem.size_of::<T>()`: the `Slice<T>` element stride, never below 1.
    pub fn size_of_type(&self, ty: &Type) -> Result<i64, String> {
        Ok(i64::from(self.type_size(ty)?.max(1)))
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

pub fn flatten_field_access(mut expr: &Expr) -> (&Expr, Vec<String>) {
    let mut fields = Vec::new();
    while let ExprKind::FieldAccess(inner, fname) = &expr.kind {
        fields.push(fname.clone());
        expr = inner;
    }
    fields.reverse();
    (expr, fields)
}

fn is_untyped_literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::ArrayLit(elems) => elems.iter().all(is_untyped_literal),
        ExprKind::ArrayRepeat(val, _) | ExprKind::ArrayRepeatConst(val, _) => {
            is_untyped_literal(val)
        }
        _ => is_numeric_literal(expr),
    }
}

pub fn join_element_types<'a>(
    elems: impl IntoIterator<Item = (&'a Expr, Option<Type>)>,
) -> Option<Type> {
    let elems: Vec<(&Expr, Option<Type>)> = elems.into_iter().collect();
    if elems.is_empty() {
        return Some(Type::I64);
    }
    let untyped = elems.iter().all(|(e, _)| is_untyped_literal(e));
    let types: Vec<&Type> = elems
        .iter()
        .filter(|(e, _)| untyped || !is_untyped_literal(e))
        .map(|(_, ty)| ty.as_ref())
        .collect::<Option<_>>()?;
    [Type::U64, Type::Usize].iter().find_map(|preferred| {
        let widest = types.iter().copied().reduce(|a, b| {
            if joins_into(a, b, untyped, preferred) {
                b
            } else {
                a
            }
        })?;
        elems
            .iter()
            .all(|(e, ty)| flows_into(e, ty.as_ref(), widest))
            .then(|| widest.clone())
    })
}

fn joins_into(from: &Type, to: &Type, untyped: bool, preferred: &Type) -> bool {
    match (from, to) {
        (Type::Array(a, n), Type::Array(b, m)) => n == m && joins_into(a, b, untyped, preferred),
        _ if untyped && from.is_integer() && to.is_float() => true,
        _ => from.can_widen_to(to) && (!to.can_widen_to(from) || to == preferred),
    }
}

fn flows_into(expr: &Expr, ty: Option<&Type>, target: &Type) -> bool {
    let elem = match ty {
        Some(Type::Array(elem, _)) => Some(&**elem),
        _ => None,
    };
    match (&expr.kind, target) {
        (ExprKind::ArrayLit(elems), Type::Slice(_)) => elems.is_empty(),
        (ExprKind::ArrayLit(elems), Type::Array(to, n)) => {
            elems.len() == *n && elems.iter().all(|e| flows_into(e, elem, to))
        }
        (ExprKind::ArrayRepeat(val, len), Type::Array(to, n)) => {
            len == n && flows_into(val, elem, to)
        }
        (ExprKind::ArrayRepeatConst(val, _), Type::Array(to, n)) => {
            matches!(ty, Some(Type::Array(_, len)) if len == n) && flows_into(val, elem, to)
        }
        _ if is_numeric_literal(expr) => {
            target.is_float() || target.is_integer() && !has_float_literal(expr)
        }
        _ => ty.is_some_and(|ty| ty.can_widen_to(target)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strukt(name: &str, fields: Vec<(String, Type)>, is_opaque: bool) -> StructDecl {
        StructDecl {
            view_fields: Vec::new(),
            is_pub: true,
            crate_name: String::new(),
            name: name.to_string(),
            defaults: vec![None; fields.len()],
            field_ranges: Vec::new(),
            fields,
            is_opaque,
            models: Vec::new(),
            invariants: if is_opaque {
                vec![Expr {
                    kind: ExprKind::Bool(true),
                    span: Span::new(1, 1),
                }]
            } else {
                Vec::new()
            },
            type_params: Vec::new(),
            mono_origin: None,
            instance_args: Vec::new(),
            span: Span::new(1, 1),
        }
    }

    #[test]
    fn unexpanded_try_is_rejected_in_defaults_and_loop_tests() {
        let span = Span::new(3, 17);
        let cond = Expr {
            kind: ExprKind::Bool(false),
            span,
        };
        let residual = Expr {
            kind: ExprKind::Try(Box::new(cond.clone())),
            span,
        };
        let mut item = strukt("Config", vec![("run".into(), Type::Bool)], false);
        item.defaults[0] = Some(residual.clone());
        let program = Program {
            structs: vec![item],
            ..Program::default()
        };
        let error = validate_program_ast(&program).unwrap_err();
        assert!(error.contains("unexpanded Try") && error.contains("3:17"));
        let test = Stmt {
            kind: StmtKind::While {
                test_prefix: vec![Stmt {
                    kind: StmtKind::Expr(residual),
                    span,
                }],
                cond,
                invariants: vec![],
                decreases: None,
                body: vec![],
            },
            span,
        };
        assert_eq!(
            validate_stmts(&[test], &BTreeSet::new()).unwrap_err(),
            error
        );
    }

    #[test]
    fn size_of_type_matches_stride_and_ignores_opacity() {
        let fields = vec![("a".to_string(), Type::U8), ("b".to_string(), Type::I64)];
        let program = Program {
            structs: vec![
                strukt("Plain", fields.clone(), false),
                strukt("Opaque", fields, true),
                strukt("Empty", Vec::new(), true),
            ],
            ..Program::default()
        };
        assert_eq!(validate_program_ast(&program), Ok(()));
        let layouts = TypeLayouts::build(&program).unwrap();
        let size = |t: Type| layouts.size_of_type(&t);
        let named = |n: &str| Type::Struct(n.to_string());
        assert_eq!(size(Type::U8), Ok(1));
        assert_eq!(size(Type::I32), Ok(4));
        assert_eq!(size(Type::Bool), Ok(8));
        assert_eq!(size(named("Plain")), Ok(16));
        assert_eq!(size(named("Opaque")), Ok(16));
        assert_eq!(size(named("Empty")), Ok(1));
        assert_eq!(size(Type::Array(Box::new(Type::U8), 0)), Ok(1));
        assert!(size(named("Missing")).is_err());
        assert!(size(Type::TypeParam("T".to_string())).is_err());
    }

    fn expr(kind: ExprKind) -> Expr {
        Expr {
            kind,
            span: Span::new(1, 1),
        }
    }

    fn arr(elem: Type, n: usize) -> Type {
        Type::Array(Box::new(elem), n)
    }

    fn lit(elems: Vec<Expr>) -> Expr {
        expr(ExprKind::ArrayLit(elems))
    }

    #[test]
    fn unresolved_repeat_lengths_join_through_the_callers_type() {
        let zeros = expr(ExprKind::ArrayRepeatConst(
            Box::new(int(0)),
            "N".to_string(),
        ));
        let row = lit(vec![int(1), var("x")]);
        let elems = |n: usize| {
            [
                (&zeros, Some(arr(Type::I64, n))),
                (&row, Some(arr(Type::I32, 2))),
            ]
        };
        assert_eq!(join_element_types(elems(2)), Some(arr(Type::I32, 2)));
        assert_eq!(join_element_types(elems(3)), None);
    }

    fn int(n: i64) -> Expr {
        expr(ExprKind::Int(n))
    }

    fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
        expr(ExprKind::BinOp(op, Box::new(l), Box::new(r)))
    }

    fn cast(x: Expr, to: Type) -> Expr {
        expr(ExprKind::Cast(Box::new(x), to))
    }

    fn neg(x: Expr) -> Expr {
        expr(ExprKind::UnOp(UnOp::Neg, Box::new(x)))
    }

    fn consts(list: Vec<(&str, Type, Expr)>) -> Result<ConstEnv, String> {
        let program = Program {
            consts: list
                .into_iter()
                .map(|(name, ty, value)| ConstDecl {
                    is_pub: false,
                    crate_name: String::new(),
                    name: name.to_string(),
                    ty,
                    value,
                    span: Span::new(1, 1),
                })
                .collect(),
            ..Program::default()
        };
        eval_program_consts(&program, &BTreeMap::new())
    }

    fn one(ty: Type, value: Expr) -> Result<i64, String> {
        consts(vec![("C", ty, value)]).map(|e| e.ints["C"])
    }

    #[test]
    fn unsigned64_consts_use_full_range() {
        let max = i64::MAX;
        let half = || bin(BinOp::Add, int(max), int(1));
        let top = || bin(BinOp::Add, half(), int(max));
        for ty in [Type::U64, Type::Usize] {
            assert_eq!(one(ty.clone(), half()), Ok(i64::MIN));
            assert_eq!(one(ty.clone(), top()), Ok(-1));
            assert!(one(ty.clone(), bin(BinOp::Add, top(), int(1))).is_err());
            assert!(one(ty.clone(), bin(BinOp::Sub, int(0), int(1))).is_err());
            assert!(one(ty.clone(), neg(int(1))).is_err());
            assert!(one(ty.clone(), bin(BinOp::Mul, top(), top())).is_err());
            assert_eq!(one(ty.clone(), bin(BinOp::Shr, half(), int(63))), Ok(1));
            assert_eq!(
                one(ty.clone(), bin(BinOp::Shl, int(1), int(63))),
                Ok(i64::MIN)
            );
            assert!(one(ty.clone(), bin(BinOp::Shl, int(1), int(64))).is_err());
            assert_eq!(one(ty.clone(), bin(BinOp::Div, top(), int(2))), Ok(max));
            assert_eq!(one(ty, bin(BinOp::Mod, top(), int(10))), Ok(5));
        }
        let env = consts(vec![
            ("BIG", Type::U64, top()),
            (
                "GT",
                Type::Bool,
                bin(BinOp::Gt, expr(ExprKind::Var("BIG".into())), int(1)),
            ),
        ])
        .unwrap();
        assert!(env.bools["GT"]);
        let var = expr(ExprKind::Var("BIG".into()));
        let folded = eval_checked_const_i64(&var, &BTreeMap::new(), &env, &|_| None);
        assert_eq!(folded, None);
        assert!(one(Type::I64, half()).is_err());
    }

    #[test]
    fn const_shifts_preserve_operand_types() {
        let shifts = |x| bin(BinOp::Shr, bin(BinOp::Shl, x, int(1)), int(1));
        let env = consts(vec![
            ("A", Type::I8, int(64)),
            ("B", Type::I8, shifts(var("A"))),
        ])
        .unwrap();
        assert_eq!(env.ints["B"], -64);
        assert_eq!(one(Type::I64, shifts(cast(int(64), Type::I8))), Ok(-64));
        assert_eq!(one(Type::I8, shifts(int(64))), Ok(64));
        assert_eq!(one(Type::U8, shifts(cast(int(255), Type::U8))), Ok(127));
    }

    #[test]
    fn const_right_shift_rejects_operand_width() {
        assert!(consts(vec![
            ("A", Type::U8, int(255)),
            ("B", Type::U8, bin(BinOp::Shr, var("A"), int(8))),
        ])
        .is_err());
    }

    #[test]
    fn const_ranges_casts_and_shifts_match_declared_types() {
        let cases = [
            (Type::I8, -128, 127),
            (Type::I16, -32768, 32767),
            (Type::I32, i32::MIN.into(), i32::MAX.into()),
            (Type::U8, 0, 255),
            (Type::U16, 0, 65535),
            (Type::U32, 0, u32::MAX.into()),
            (Type::I64, i64::MIN, i64::MAX),
        ];
        for (ty, lo, hi) in cases {
            assert_eq!(one(ty.clone(), int(lo)), Ok(lo));
            assert_eq!(one(ty.clone(), int(hi)), Ok(hi));
            if ty != Type::I64 {
                assert!(one(ty.clone(), int(hi + 1)).is_err());
                assert!(one(ty.clone(), int(lo - 1)).is_err());
                assert!(one(Type::I64, cast(int(hi + 1), ty.clone())).is_err());
            }
        }
        assert_eq!(one(Type::I64, bin(BinOp::Shr, int(-8), int(1))), Ok(-4));
        assert!(one(Type::I64, neg(int(i64::MIN))).is_err());
        assert!(one(Type::I64, bin(BinOp::Div, int(i64::MIN), int(-1))).is_err());
        assert!(one(Type::I64, bin(BinOp::Div, int(1), int(0))).is_err());
        assert!(one(Type::I8, bin(BinOp::Shl, int(1), int(10))).is_err());
        assert!(one(Type::U64, cast(int(-1), Type::U64)).is_err());
        assert!(one(Type::I64, cast(int(1), Type::Bool)).is_err());
        assert!(one(Type::Bool, int(1)).is_err());
        assert!(one(Type::I64, expr(ExprKind::Bool(true))).is_err());
        assert!(one(Type::F64, int(1)).is_err());
    }

    fn float(f: f64) -> Expr {
        expr(ExprKind::Float(f.to_bits()))
    }

    #[test]
    fn float_const_casts_check_truncated_values_across_the_full_integer_range() {
        let to_u64 = |x| one(Type::U64, cast(x, Type::U64));
        let half = float(9223372036854775808.0);
        assert_eq!(to_u64(half.clone()), Ok(i64::MIN));
        assert_eq!(to_u64(cast(half, Type::F32)), Ok(i64::MIN));
        assert_eq!(to_u64(float(18446744073709549568.0)), Ok(-2048));
        assert_eq!(to_u64(float(-0.5)), Ok(0));
        for value in [
            -1.0,
            18446744073709551616.0,
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ] {
            assert!(to_u64(float(value)).is_err(), "{value}");
        }
        let to_i8 = |x| one(Type::I8, cast(float(x), Type::I8));
        assert_eq!(to_i8(-128.5), Ok(-128));
        assert_eq!(to_i8(127.5), Ok(127));
        assert!(to_i8(-129.0).is_err());
        assert!(to_i8(1000.0).is_err());
    }

    fn var(name: &str) -> Expr {
        expr(ExprKind::Var(name.into()))
    }

    const A: f32 = 0.7;
    const B: f32 = 10.0;

    fn with_f32_operands(ty: Type, value: Expr) -> ConstEnv {
        consts(vec![
            ("C", ty, value),
            ("A", Type::F32, float(0.7)),
            ("B", Type::F32, float(10.0)),
            ("W", Type::F64, float(0.7)),
        ])
        .unwrap()
    }

    #[test]
    fn f32_constants_fold_like_f32_arithmetic() {
        use BinOp::*;
        let ab = |op| bin(op, var("A"), var("B"));
        let third = || cast(bin(Div, float(1.0), float(3.0)), Type::F32);
        let t = (1.0f64 / 3.0) as f32;
        let cases = [
            ("add", ab(Add), A + B),
            ("sub", ab(Sub), A - B),
            ("mul", ab(Mul), A * B),
            ("div", ab(Div), A / B),
            ("neg", neg(ab(Mul)), -(A * B)),
            ("literal right", bin(Mul, var("A"), float(0.1)), A * 0.1),
            ("literal left", bin(Sub, float(0.1), var("A")), 0.1 - A),
            (
                "literal expression operand",
                bin(Mul, var("A"), bin(Add, float(0.1), float(0.2))),
                A * ((0.1f64 + 0.2f64) as f32),
            ),
            ("cast operand", bin(Mul, third(), var("B")), t * B),
            ("two casts", bin(Add, third(), third()), t + t),
            (
                "nested",
                bin(Add, ab(Mul), bin(Div, var("A"), third())),
                A * B + A / t,
            ),
            (
                "left to right",
                bin(Sub, bin(Add, var("A"), float(1e8)), float(1e8)),
                (A + 1e8) - 1e8,
            ),
            (
                "integer cast rounds once",
                cast(int(9007199791611905), Type::F32),
                9007199791611905i64 as f32,
            ),
        ];
        for (what, e, expected) in cases {
            let bits = |ty| with_f32_operands(ty, e.clone()).floats["C"];
            assert_eq!(bits(Type::F32), u64::from(expected.to_bits()), "{what}");
            assert_eq!(
                bits(Type::F64),
                f64::from(expected).to_bits(),
                "{what} widened"
            );
            let scaled = bin(Mul, e.clone(), float(1000.0));
            let truncated = with_f32_operands(Type::I64, cast(scaled, Type::I64)).ints["C"];
            assert_eq!(truncated, (expected * 1000.0) as i64, "{what} truncated");
        }
    }

    #[test]
    fn f32_products_truncate_after_f32_rounding() {
        let product = || bin(BinOp::Mul, var("A"), var("B"));
        let to_int = |e| with_f32_operands(Type::I64, cast(e, Type::I64)).ints["C"];
        assert_eq!((f64::from(A) * f64::from(B)) as i64, 6);
        assert_eq!(to_int(product()), 7);
        assert_eq!(to_int(neg(product())), -7);
        assert_eq!(to_int(cast(product(), Type::F64)), 7);
        let wide = |x| cast(var(x), Type::F64);
        assert_eq!(to_int(bin(BinOp::Mul, wide("A"), wide("B"))), 6);
        let chain = consts(vec![
            (
                "D",
                Type::I64,
                cast(bin(BinOp::Add, var("P"), var("A")), Type::I64),
            ),
            ("P", Type::F32, product()),
            (
                "E",
                Type::I32,
                cast(bin(BinOp::Mul, var("P"), float(1.0)), Type::I32),
            ),
            ("A", Type::F32, float(0.7)),
            ("B", Type::F32, float(10.0)),
        ])
        .unwrap();
        assert_eq!(chain.ints["D"], (A * B + A) as i64);
        assert_eq!(chain.ints["E"], 7);
    }

    #[test]
    fn f32_comparisons_use_the_operand_type() {
        let holds = |op, l, r| with_f32_operands(Type::Bool, bin(op, l, r)).bools["C"];
        let product = || bin(BinOp::Mul, var("A"), var("B"));
        assert!(holds(BinOp::Eq, product(), float(7.0)));
        assert!(holds(BinOp::Ge, product(), float(7.0)));
        assert!(!holds(BinOp::Lt, product(), float(7.0)));
        assert!(holds(BinOp::Eq, var("A"), float(0.7)));
        assert!(!holds(BinOp::Ne, float(0.7), var("A")));
        assert!(!holds(BinOp::Gt, float(0.7), var("A")));
        assert!(holds(BinOp::Le, float(0.7), var("A")));
        assert!(holds(BinOp::Eq, var("W"), float(0.7)));
        assert!(holds(BinOp::Ne, cast(var("A"), Type::F64), float(0.7)));
    }

    #[test]
    fn literal_float_expressions_round_once() {
        let sum = || {
            bin(
                BinOp::Sub,
                bin(BinOp::Add, float(16777216.0), float(1.0)),
                float(16777216.0),
            )
        };
        assert_eq!((16777216.0f32 + 1.0) - 16777216.0, 0.0);
        for value in [sum(), cast(sum(), Type::F32)] {
            let env = with_f32_operands(Type::F32, value);
            assert_eq!(env.floats["C"], u64::from(1.0f32.to_bits()));
        }
        let env = with_f32_operands(Type::I64, cast(cast(sum(), Type::F32), Type::I64));
        assert_eq!(env.ints["C"], 1);
        let env = with_f32_operands(Type::F64, bin(BinOp::Mul, var("W"), float(10.0)));
        assert_eq!(env.floats["C"], (0.7f64 * 10.0).to_bits());
    }

    fn layout_error(structs: Vec<StructDecl>) -> String {
        TypeLayouts::build(&Program {
            structs,
            ..Program::default()
        })
        .unwrap_err()
    }

    #[test]
    fn recursive_by_value_types_are_errors() {
        let s = |n: &str, t: Type| strukt(n, vec![("f".to_string(), t)], false);
        let named = |n: &str| Type::Struct(n.to_string());
        assert!(layout_error(vec![s("A", named("A"))]).contains("cyclic struct"));
        assert!(layout_error(vec![s("A", named("B")), s("B", named("A"))]).contains("cyclic"));
        let arr = Type::Array(Box::new(named("A")), 0);
        assert!(layout_error(vec![s("A", arr)]).contains("cyclic"));
        let deep: Vec<StructDecl> = (0..100_000)
            .map(|i| s(&format!("S{i}"), named(&format!("S{}", i + 1))))
            .collect();
        assert!(layout_error(deep).contains("levels deep"));
        let through_slice = Program {
            structs: vec![s("N", Type::Slice(Box::new(named("N"))))],
            ..Program::default()
        };
        assert!(TypeLayouts::build(&through_slice).is_ok());
        let looped = Program {
            structs: vec![s("A", Type::Enum("E".to_string()))],
            enums: vec![EnumDecl {
                is_pub: false,
                crate_name: String::new(),
                name: "E".to_string(),
                variants: vec![EnumVariantDecl {
                    name: "V".to_string(),
                    discriminant: 0,
                    payload: Some(named("A")),
                }],
                type_params: Vec::new(),
                mono_origin: None,
                span: Span::new(1, 1),
            }],
            ..Program::default()
        };
        assert!(TypeLayouts::build(&looped).unwrap_err().contains("cyclic"));
    }
}
