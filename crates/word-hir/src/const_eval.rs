use std::collections::{BTreeMap, HashMap, HashSet};
use word_ast::ast::{
    builtin_os_result_enums, BinOp, ConstDecl, Expr, ExprKind, Program, Type, UnOp,
};

const MAX_EXPR_DEPTH: usize = 128;

pub fn fold_integer_literal(op: BinOp, a: i128, b: i128) -> Option<i128> {
    let (a, b) = (i64::try_from(a).ok()?, i64::try_from(b).ok()?);
    let shift = u32::try_from(b).ok().filter(|k| *k < i64::BITS);
    let value = match op {
        BinOp::Add => a.checked_add(b)?,
        BinOp::Sub => a.checked_sub(b)?,
        BinOp::Mul => a.checked_mul(b)?,
        BinOp::Div => a.checked_div(b)?,
        BinOp::Mod => a.checked_rem(b)?,
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        BinOp::Shr => a >> shift?,
        BinOp::Shl => {
            let k = shift?;
            let shifted = a.wrapping_shl(k);
            (shifted >> k == a).then_some(shifted)?
        }
        _ => return None,
    };
    Some(i128::from(value))
}

pub fn literal_integer(expr: &Expr) -> Option<i128> {
    fn eval(expr: &Expr, depth: usize) -> Option<i128> {
        let next = depth.checked_sub(1)?;
        match &expr.kind {
            ExprKind::Int(n) => Some(i128::from(*n)),
            ExprKind::UnOp(UnOp::Neg, x) => fold_integer_literal(BinOp::Sub, 0, eval(x, next)?),
            ExprKind::BinOp(op, l, r) => fold_integer_literal(*op, eval(l, next)?, eval(r, next)?),
            _ => None,
        }
    }
    eval(expr, MAX_EXPR_DEPTH)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstVal {
    Int(i128),
    Bool(bool),
    Float(u64),
}

#[derive(Debug, Default, Clone)]
pub struct ConstTable {
    pub values: BTreeMap<String, ConstVal>,
}

impl ConstTable {
    pub fn get_usize(&self, crate_name: &str, name: &str) -> Option<usize> {
        let val = self.get_i128(crate_name, name)?;
        usize::try_from(val).ok()
    }

    pub fn get_i64(&self, crate_name: &str, name: &str) -> Option<i64> {
        let val = self.get_i128(crate_name, name)?;
        i64::try_from(val).ok()
    }

    pub fn get_i128(&self, crate_name: &str, name: &str) -> Option<i128> {
        if !crate_name.is_empty() && !name.contains("::") {
            let qual = format!("{}::{}", crate_name, name);
            if let Some(ConstVal::Int(v)) = self.values.get(&qual) {
                return Some(*v);
            }
            let mangled = format!("{}__{}", crate_name.replace('-', "_"), name);
            if let Some(ConstVal::Int(v)) = self.values.get(&mangled) {
                return Some(*v);
            }
        }
        if let Some(ConstVal::Int(v)) = self.values.get(name) {
            return Some(*v);
        }
        if name.contains("::") {
            let mangled = name.replace("::", "__");
            if let Some(ConstVal::Int(v)) = self.values.get(&mangled) {
                return Some(*v);
            }
        }
        None
    }

    pub fn as_i64_map(&self) -> HashMap<String, i64> {
        let mut out = HashMap::new();
        for (k, v) in &self.values {
            if let ConstVal::Int(n) = v {
                if let Ok(i) = i64::try_from(*n) {
                    out.insert(k.clone(), i);
                }
            }
        }
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FloatTy {
    F32,
    F64,
}

impl FloatTy {
    fn of(ty: &Type) -> Option<Self> {
        match ty {
            Type::F32 => Some(Self::F32),
            Type::F64 => Some(Self::F64),
            _ => None,
        }
    }

    fn round(self, val: f64) -> f64 {
        match self {
            Self::F32 => f64::from(val as f32),
            Self::F64 => val,
        }
    }

    fn convert_int(self, n: i128) -> f64 {
        match self {
            Self::F32 => f64::from(n as f32),
            Self::F64 => n as f64,
        }
    }
}

#[derive(Clone, Copy)]
struct Folded {
    val: ConstVal,
    float: Option<FloatTy>,
}

impl Folded {
    fn exact(val: ConstVal) -> Self {
        Self { val, float: None }
    }
}

fn fold_float_op<T>(op: &BinOp, a: T, b: T) -> Option<ConstVal>
where
    T: Copy
        + PartialOrd
        + Into<f64>
        + std::ops::Add<Output = T>
        + std::ops::Sub<Output = T>
        + std::ops::Mul<Output = T>
        + std::ops::Div<Output = T>,
{
    let value = match op {
        BinOp::Add => a + b,
        BinOp::Sub => a - b,
        BinOp::Mul => a * b,
        BinOp::Div => a / b,
        BinOp::Eq => return Some(ConstVal::Bool(a == b)),
        BinOp::Ne => return Some(ConstVal::Bool(a != b)),
        BinOp::Lt => return Some(ConstVal::Bool(a < b)),
        BinOp::Le => return Some(ConstVal::Bool(a <= b)),
        BinOp::Gt => return Some(ConstVal::Bool(a > b)),
        BinOp::Ge => return Some(ConstVal::Bool(a >= b)),
        _ => return None,
    };
    Some(ConstVal::Float(value.into().to_bits()))
}

struct EvalCtx<'a> {
    by_key: HashMap<String, &'a ConstDecl>,
    enums: HashMap<String, HashMap<String, i64>>,
    enum_discs: HashMap<String, Vec<i64>>,
    table: ConstTable,
    failed: HashSet<String>,
}

fn collect_const_deps(expr: &Expr, out: &mut Vec<String>) -> Option<word_ast::Span> {
    let mut stack: Vec<&Expr> = vec![expr];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::SpecInt(n) if crate::typeck::wide_literal(n.0) => {}
            ExprKind::SpecInt(_) | ExprKind::RefSubject(_) => return Some(cur.span),
            ExprKind::Var(name) => out.push(name.clone()),
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => stack.push(x),
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                stack.push(r);
                stack.push(l);
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    stack.push(v);
                }
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => stack.push(p),
            ExprKind::Call { args, .. } => stack.extend(args),
            ExprKind::MethodCall { receiver, args, .. } => {
                stack.push(receiver);
                stack.extend(args);
            }
            _ => {}
        }
    }
    None
}

pub fn eval_program_consts(program: &Program) -> ConstTable {
    eval_checked(program, &mut Vec::new())
}

pub(crate) fn eval_checked(program: &Program, errors: &mut Vec<crate::HirError>) -> ConstTable {
    let mut by_key: HashMap<String, &ConstDecl> = HashMap::new();
    let mut keys: Vec<String> = Vec::with_capacity(program.consts.len());
    for c in &program.consts {
        let key = const_key(&c.crate_name, &c.name);
        by_key.insert(key.clone(), c);
        by_key.entry(c.name.clone()).or_insert(c);
        keys.push(key);
    }
    let mut enums: HashMap<String, HashMap<String, i64>> = HashMap::new();
    let mut enum_discs: HashMap<String, Vec<i64>> = HashMap::new();
    for e in builtin_os_result_enums()
        .into_iter()
        .chain(program.enums.iter().cloned())
    {
        let mut vmap = HashMap::new();
        let mut discs = Vec::with_capacity(e.variants.len());
        for v in &e.variants {
            if v.payload.is_none() {
                vmap.insert(v.name.clone(), v.discriminant);
            }
            discs.push(v.discriminant);
        }
        enums.insert(e.name.clone(), vmap.clone());
        enum_discs.insert(e.name.clone(), discs.clone());
        if !e.crate_name.is_empty() && !e.name.contains("::") {
            let qual = format!("{}::{}", e.crate_name, e.name);
            enums.insert(qual.clone(), vmap);
            enum_discs.insert(qual, discs);
        }
    }
    let mut ctx = EvalCtx {
        by_key,
        enums,
        enum_discs,
        table: ConstTable::default(),
        failed: HashSet::new(),
    };
    let mut deps_map: HashMap<String, Vec<String>> = HashMap::with_capacity(keys.len());
    for key in &keys {
        if let Some(&decl) = ctx.by_key.get(key) {
            let mut raw = Vec::new();
            if let Some(span) = collect_const_deps(&decl.value, &mut raw) {
                errors.push(crate::HirError {
                    code: "E_RANGE_SPEC",
                    owner_crate: decl.crate_name.clone(),
                    function: decl.name.clone(),
                    span,
                    message: "range-only expression in a constant initializer".into(),
                });
                ctx.failed.insert(key.clone());
                continue;
            }
            let mut resolved = Vec::new();
            for name in raw {
                if let Some((dk, _)) = ctx.lookup_decl(&decl.crate_name, &name) {
                    resolved.push(dk);
                }
            }
            deps_map.insert(key.clone(), resolved);
        }
    }
    let mut state: HashMap<String, u8> = HashMap::with_capacity(keys.len());
    let mut order: Vec<String> = Vec::with_capacity(keys.len());
    for root in &keys {
        if state.contains_key(root) {
            continue;
        }
        let mut stack: Vec<(String, usize)> = vec![(root.clone(), 0)];
        state.insert(root.clone(), 1);
        while let Some((cur, idx)) = stack.last_mut() {
            let next_dep = deps_map.get(cur).and_then(|ds| ds.get(*idx)).cloned();
            if let Some(dep) = next_dep {
                *idx += 1;
                match state.get(&dep).copied() {
                    None => {
                        state.insert(dep.clone(), 1);
                        stack.push((dep, 0));
                    }
                    Some(1) => {
                        ctx.failed.insert(dep);
                        ctx.failed.insert(cur.clone());
                    }
                    Some(_) => {}
                }
            } else {
                let done = cur.clone();
                stack.pop();
                state.insert(done.clone(), 2);
                order.push(done);
            }
        }
    }
    for key in order {
        let _ = ctx.eval_named_topo(&key);
    }
    for c in &program.consts {
        let key = const_key(&c.crate_name, &c.name);
        if let Some(&val) = ctx.table.values.get(&key) {
            ctx.table.values.entry(c.name.clone()).or_insert(val);
            if !c.crate_name.is_empty() && !c.name.contains("::") {
                let mangled = format!("{}__{}", c.crate_name.replace('-', "_"), c.name);
                ctx.table.values.entry(mangled).or_insert(val);
            }
        }
    }
    ctx.table
}

fn const_key(crate_name: &str, name: &str) -> String {
    if crate_name.is_empty() || name.contains("::") {
        name.to_string()
    } else {
        format!("{}::{}", crate_name, name)
    }
}

fn const_fits(n: i128, ty: &Type) -> bool {
    if ty.is_integer() {
        ty.int_bounds()
            .is_some_and(|(lo, hi)| (lo..=hi).contains(&n))
    } else {
        (i64::MIN as i128..=i64::MAX as i128).contains(&n)
    }
}

impl<'a> EvalCtx<'a> {
    fn lookup_decl(&self, crate_name: &str, name: &str) -> Option<(String, &'a ConstDecl)> {
        if !crate_name.is_empty() && !name.contains("::") {
            let qual = format!("{}::{}", crate_name, name);
            if let Some(&d) = self.by_key.get(&qual) {
                return Some((qual, d));
            }
            let mangled = format!("{}__{}", crate_name.replace('-', "_"), name);
            if let Some(&d) = self.by_key.get(&mangled) {
                return Some((const_key(&d.crate_name, &d.name), d));
            }
        }
        if let Some(&d) = self.by_key.get(name) {
            return Some((const_key(&d.crate_name, &d.name), d));
        }
        if name.contains("::") {
            let mangled = name.replace("::", "__");
            if let Some(&d) = self.by_key.get(&mangled) {
                return Some((const_key(&d.crate_name, &d.name), d));
            }
        }
        None
    }

    fn eval_named_topo(&mut self, key: &str) -> Option<ConstVal> {
        if let Some(&v) = self.table.values.get(key) {
            return Some(v);
        }
        if self.failed.contains(key) {
            return None;
        }
        let decl = *self.by_key.get(key)?;
        let raw = self.eval_expr(&decl.crate_name, &decl.value, &decl.ty, 0);
        let checked = raw.and_then(|Folded { val: v, .. }| match (&decl.ty, v) {
            (Type::Bool, ConstVal::Bool(_)) => Some(v),
            (ty, ConstVal::Float(bits)) => {
                let value = FloatTy::of(ty)?.round(f64::from_bits(bits));
                Some(ConstVal::Float(value.to_bits()))
            }
            (ty, ConstVal::Int(n)) if ty.is_integer() => {
                let (lo, hi) = ty.int_bounds()?;
                (lo..=hi).contains(&n).then_some(v)
            }
            (Type::Enum(ename), ConstVal::Int(n)) => {
                let qual = const_key(&decl.crate_name, ename);
                let discs = self
                    .enum_discs
                    .get(&qual)
                    .or_else(|| self.enum_discs.get(ename))?;
                discs.iter().any(|d| *d as i128 == n).then_some(v)
            }
            _ => None,
        });
        if let Some(v) = checked {
            self.table.values.insert(key.to_string(), v);
        } else {
            self.failed.insert(key.to_string());
        }
        checked
    }

    fn eval_binop(op: &BinOp, l: Folded, r: Folded, owner_ty: &Type) -> Option<Folded> {
        let (ConstVal::Float(a), ConstVal::Float(b)) = (l.val, r.val) else {
            return Self::eval_exact_binop(op, l.val, r.val, owner_ty).map(Folded::exact);
        };
        let (a, b) = (f64::from_bits(a), f64::from_bits(b));
        let float = match (l.float, r.float) {
            (Some(x), Some(y)) if x != y => Some(FloatTy::F64),
            (x, y) => x.or(y),
        };
        let val = match float {
            Some(FloatTy::F32) => fold_float_op(op, a as f32, b as f32)?,
            _ => fold_float_op(op, a, b)?,
        };
        let float = float.filter(|_| matches!(val, ConstVal::Float(_)));
        Some(Folded { val, float })
    }

    fn eval_exact_binop(
        op: &BinOp,
        lv: ConstVal,
        rv: ConstVal,
        owner_ty: &Type,
    ) -> Option<ConstVal> {
        match (op, lv, rv) {
            (BinOp::Add, ConstVal::Int(a), ConstVal::Int(b)) => a
                .checked_add(b)
                .filter(|r| const_fits(*r, owner_ty))
                .map(ConstVal::Int),
            (BinOp::Sub, ConstVal::Int(a), ConstVal::Int(b)) => a
                .checked_sub(b)
                .filter(|r| const_fits(*r, owner_ty))
                .map(ConstVal::Int),
            (BinOp::Mul, ConstVal::Int(a), ConstVal::Int(b)) => a
                .checked_mul(b)
                .filter(|r| const_fits(*r, owner_ty))
                .map(ConstVal::Int),
            (BinOp::Div, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => a
                .checked_div(b)
                .filter(|r| const_fits(*r, owner_ty))
                .map(ConstVal::Int),
            (BinOp::Mod, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => a
                .checked_rem(b)
                .filter(|r| const_fits(*r, owner_ty))
                .map(ConstVal::Int),
            (BinOp::BitAnd, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Int(a & b)),
            (BinOp::BitOr, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Int(a | b)),
            (BinOp::BitXor, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Int(a ^ b)),
            (BinOp::Eq, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a == b)),
            (BinOp::Ne, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a != b)),
            (BinOp::Lt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a < b)),
            (BinOp::Le, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a <= b)),
            (BinOp::Gt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a > b)),
            (BinOp::Ge, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a >= b)),
            (BinOp::Eq, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a == b)),
            (BinOp::Ne, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a != b)),
            (BinOp::And, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a && b)),
            (BinOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a || b)),
            _ => None,
        }
    }

    fn eval_expr(
        &mut self,
        crate_name: &str,
        expr: &Expr,
        owner_ty: &Type,
        depth: usize,
    ) -> Option<Folded> {
        if depth > MAX_EXPR_DEPTH {
            return None;
        }
        match &expr.kind {
            ExprKind::SpecInt(n) if crate::typeck::wide_literal(n.0) => {
                Some(Folded::exact(ConstVal::Int(n.0)))
            }
            ExprKind::Int(n) => Some(Folded::exact(ConstVal::Int(*n as i128))),
            ExprKind::Bool(b) => Some(Folded::exact(ConstVal::Bool(*b))),
            ExprKind::Float(bits) => Some(Folded::exact(ConstVal::Float(*bits))),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                ..
            } => {
                if payload.is_some() {
                    return None;
                }
                let qual = const_key(crate_name, enum_name);
                let disc = self
                    .enums
                    .get(&qual)
                    .or_else(|| self.enums.get(enum_name))
                    .and_then(|m| m.get(variant))?;
                Some(Folded::exact(ConstVal::Int(*disc as i128)))
            }
            ExprKind::Var(name) => {
                let (k, decl) = self.lookup_decl(crate_name, name)?;
                let val = self.table.values.get(&k).copied()?;
                Some(Folded {
                    val,
                    float: FloatTy::of(&decl.ty),
                })
            }
            ExprKind::UnOp(op, x) => {
                let Folded { val, float } = self.eval_expr(crate_name, x, owner_ty, depth + 1)?;
                let val = match (op, val) {
                    (UnOp::Neg, ConstVal::Float(bits)) => {
                        ConstVal::Float((-f64::from_bits(bits)).to_bits())
                    }
                    (UnOp::Neg, ConstVal::Int(n)) => {
                        ConstVal::Int(n.checked_neg().filter(|r| const_fits(*r, owner_ty))?)
                    }
                    (UnOp::Not, ConstVal::Bool(b)) => ConstVal::Bool(!b),
                    _ => return None,
                };
                Some(Folded { val, float })
            }
            ExprKind::Cast(x, to) => {
                let v = self.eval_expr(crate_name, x, owner_ty, depth + 1)?.val;
                if let Some(float) = FloatTy::of(to) {
                    let value = match v {
                        ConstVal::Int(n) => float.convert_int(n),
                        ConstVal::Float(bits) => float.round(f64::from_bits(bits)),
                        ConstVal::Bool(_) => return None,
                    };
                    let val = ConstVal::Float(value.to_bits());
                    return Some(Folded {
                        val,
                        float: Some(float),
                    });
                }
                let (lo, hi) = to.int_bounds()?;
                let n = match v {
                    ConstVal::Int(n) => n,
                    ConstVal::Bool(b) => i128::from(b),
                    ConstVal::Float(bits) => {
                        let value = f64::from_bits(bits);
                        let trunc = value.trunc();
                        if !value.is_finite() || trunc < lo as f64 || trunc >= (hi + 1) as f64 {
                            return None;
                        }
                        trunc as i128
                    }
                };
                if (lo..=hi).contains(&n) {
                    Some(Folded::exact(ConstVal::Int(n)))
                } else {
                    None
                }
            }
            ExprKind::BinOp(_, _, _) => {
                let mut cur = expr;
                let mut chain: Vec<(&BinOp, &Expr, &Expr)> = Vec::new();
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    chain.push((op, l, r));
                    cur = l;
                }
                let mut acc = self.eval_expr(crate_name, cur, owner_ty, depth + 1)?;
                for (op, lhs, r) in chain.into_iter().rev() {
                    let rv = self.eval_expr(crate_name, r, owner_ty, depth + 1)?;
                    acc = match (op, acc.val, rv.val) {
                        (BinOp::Shl | BinOp::Shr, ConstVal::Int(a), ConstVal::Int(b)) => {
                            let value = word_ast::const_shift(*op, lhs, a, b, owner_ty, |name| {
                                self.lookup_decl(crate_name, name)
                                    .map(|(_, decl)| decl.ty.clone())
                            })
                            .ok()?;
                            Folded::exact(ConstVal::Int(value))
                        }
                        _ => Self::eval_binop(op, acc, rv, owner_ty)?,
                    };
                }
                Some(acc)
            }
            _ => None,
        }
    }
}

pub fn fold_named_arrays_in_type(ty: &Type, crate_name: &str, consts: &ConstTable) -> Type {
    match ty {
        Type::NamedArray(elem, name) => {
            let e = fold_named_arrays_in_type(elem, crate_name, consts);
            if let Some(len) = consts.get_usize(crate_name, name) {
                Type::Array(Box::new(e), len)
            } else {
                Type::NamedArray(Box::new(e), name.clone())
            }
        }
        Type::Array(elem, n) => Type::Array(
            Box::new(fold_named_arrays_in_type(elem, crate_name, consts)),
            *n,
        ),
        Type::Slice(elem) => Type::Slice(Box::new(fold_named_arrays_in_type(
            elem, crate_name, consts,
        ))),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| fold_named_arrays_in_type(a, crate_name, consts))
                .collect(),
        },
        other => other.clone(),
    }
}
