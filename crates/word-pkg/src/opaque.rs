use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::*;
use word_ast::sourcemap::SourceMap;

use crate::{PkgError, PkgErrorCode};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Read,
    Move,
    Inout,
}

struct Sig {
    type_params: Vec<String>,
    params: Vec<(Type, Ownership)>,
    ret: Type,
}

struct Env<'a> {
    crate_name: &'a str,
    structs: BTreeMap<&'a str, &'a StructDecl>,
    enums: BTreeMap<&'a str, &'a EnumDecl>,
    aliases: BTreeMap<&'a str, &'a Type>,
    consts: BTreeMap<&'a str, &'a Type>,
    fns: BTreeMap<String, Sig>,
    drops: DropInfo,
    any_opaque: bool,
}

type Locals = BTreeMap<String, Type>;

struct Violation {
    message: String,
    span: Span,
}

pub(crate) fn check_resolved_program(
    prog: &Program,
    own_extern_fns: &[ExternFnDecl],
    crate_name: &str,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let any_opaque = prog
        .structs
        .iter()
        .any(|s| s.is_opaque && s.crate_name != crate_name);
    if !any_opaque {
        return Ok(());
    }
    let env = Env::from_program(crate_name, prog, any_opaque);
    env.check_resolved(prog, own_extern_fns).map_err(|v| {
        let mut err = PkgError::new(PkgErrorCode::OpaqueViolation, v.message)
            .with_crate(crate_name)
            .with_hint("use the functions exported by the crate that defines the opaque struct");
        if let Some((_, path)) = source_map.get(v.span.file_id) {
            err = err.with_file(path);
        }
        err.line = Some(v.span.line);
        err.col = Some(v.span.col);
        err
    })
}

fn head(ty: &Type) -> Option<&str> {
    match ty {
        Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => Some(n),
        _ => None,
    }
}

fn type_args(ty: &Type) -> &[Type] {
    match ty {
        Type::Generic { args, .. } => args,
        _ => &[],
    }
}

fn is_open(ty: &Type) -> bool {
    match ty {
        Type::TypeParam(_) | Type::Infer => true,
        Type::Generic { args, .. } => args.iter().any(is_open),
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => is_open(e),
        _ => false,
    }
}

fn substitute(ty: &Type, map: &BTreeMap<String, Type>) -> Type {
    match ty {
        Type::TypeParam(p) => map.get(p).cloned().unwrap_or(Type::Infer),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| substitute(a, map)).collect(),
        },
        Type::Array(e, n) => Type::Array(Box::new(substitute(e, map)), *n),
        Type::Slice(e) => Type::Slice(Box::new(substitute(e, map))),
        other => other.clone(),
    }
}

fn unify(pattern: &Type, actual: &Type, map: &mut BTreeMap<String, Type>) {
    match (pattern, actual) {
        (_, Type::Infer) => {}
        (Type::TypeParam(p), _) => {
            map.entry(p.clone()).or_insert_with(|| actual.clone());
        }
        (Type::Generic { args: a, .. }, Type::Generic { args: b, .. }) => {
            for (x, y) in a.iter().zip(b) {
                unify(x, y, map);
            }
        }
        (Type::Array(a, _), Type::Array(b, _)) | (Type::Slice(a), Type::Slice(b)) => {
            unify(a, b, map)
        }
        _ => {}
    }
}

fn bind(params: &[String], args: &[Type]) -> BTreeMap<String, Type> {
    params.iter().cloned().zip(args.iter().cloned()).collect()
}

impl<'a> Env<'a> {
    fn from_program(crate_name: &'a str, prog: &'a Program, any_opaque: bool) -> Self {
        let mut env = Env {
            crate_name,
            structs: prog.structs.iter().map(|s| (s.name.as_str(), s)).collect(),
            enums: prog.enums.iter().map(|e| (e.name.as_str(), e)).collect(),
            aliases: prog
                .type_aliases
                .iter()
                .map(|a| (a.name.as_str(), &a.base))
                .collect(),
            consts: prog
                .consts
                .iter()
                .map(|c| (c.name.as_str(), &c.ty))
                .collect(),
            fns: BTreeMap::new(),
            drops: DropInfo::new(prog),
            any_opaque,
        };
        for iface in &prog.ifaces {
            for m in &iface.methods {
                let mut type_params = Vec::with_capacity(1 + iface.type_params.len());
                type_params.push("Self".to_string());
                type_params.extend(iface.type_params.iter().cloned());
                env.fns.insert(
                    format!("__iface::{}::{}", iface.name, m.name),
                    Sig {
                        type_params,
                        params: m
                            .params
                            .iter()
                            .map(|p| (p.ty.clone(), p.ownership))
                            .collect(),
                        ret: m.ret_ty.clone(),
                    },
                );
            }
        }
        for f in &prog.functions {
            env.fns.insert(
                f.name.clone(),
                Sig {
                    type_params: f.type_params.clone(),
                    params: f
                        .params
                        .iter()
                        .map(|p| (p.ty.clone(), p.ownership))
                        .collect(),
                    ret: f.ret_ty.clone(),
                },
            );
        }
        for f in &prog.extern_fns {
            env.fns.insert(
                f.name.clone(),
                Sig {
                    type_params: Vec::new(),
                    params: f
                        .params
                        .iter()
                        .map(|p| (p.ty.clone(), p.ownership))
                        .collect(),
                    ret: f.ret_ty.clone(),
                },
            );
        }
        env
    }

    fn expand(&self, ty: &Type) -> Type {
        let mut ty = ty.clone();
        for _ in 0..=self.aliases.len() {
            let base = head(&ty).and_then(|n| self.aliases.get(n));
            match base {
                Some(base) => ty = (*base).clone(),
                None => break,
            }
        }
        ty
    }

    fn foreign_opaque(&self, name: &str) -> bool {
        self.structs
            .get(name)
            .is_some_and(|s| s.is_opaque && s.crate_name != self.crate_name)
    }

    fn mentions_foreign_opaque(&self, ty: &Type) -> Option<String> {
        let mut visiting: BTreeSet<String> = BTreeSet::new();
        let mut stack: Vec<Type> = vec![ty.clone()];
        while let Some(cur) = stack.pop() {
            let expanded = self.expand(&cur);
            if let Some(name) = head(&expanded) {
                if self.foreign_opaque(name) {
                    return Some(name.to_string());
                }
            }
            match expanded {
                Type::Slice(e) | Type::Array(e, _) | Type::NamedArray(e, _) => {
                    stack.push(*e);
                }
                Type::Struct(name) => {
                    if !visiting.insert(name.clone()) {
                        continue;
                    }
                    if let Some(s) = self.structs.get(name.as_str()) {
                        for (_, fty) in &s.fields {
                            stack.push(fty.clone());
                        }
                    }
                }
                Type::Enum(name) => {
                    if !visiting.insert(name.clone()) {
                        continue;
                    }
                    if let Some(e) = self.enums.get(name.as_str()) {
                        for v in &e.variants {
                            if let Some(pty) = &v.payload {
                                stack.push(pty.clone());
                            }
                        }
                    }
                }
                Type::Generic { name, args } => {
                    for a in args {
                        stack.push(a);
                    }
                    if !visiting.insert(name.clone()) {
                        continue;
                    }
                    if let Some(s) = self.structs.get(name.as_str()) {
                        for (_, fty) in &s.fields {
                            stack.push(fty.clone());
                        }
                    }
                    if let Some(e) = self.enums.get(name.as_str()) {
                        for v in &e.variants {
                            if let Some(pty) = &v.payload {
                                stack.push(pty.clone());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Why `field` of a value of type `base` may not be mutated here, if it may not.
    fn guard(&self, base: &Type, field: &str) -> Option<String> {
        let base = self.expand(base);
        match &base {
            Type::TypeParam(p) if self.any_opaque => Some(format!(
                "field `{}` of type parameter `{}` may belong to an opaque struct",
                field, p
            )),
            _ => match head(&base).filter(|n| self.structs.contains_key(n)) {
                Some(n) => self.foreign_opaque(n).then(|| {
                    format!(
                        "field `{}` of opaque struct `{}` can only be changed by its defining crate",
                        field, n
                    )
                }),
                None => self
                    .structs
                    .values()
                    .find(|s| {
                        self.foreign_opaque(&s.name) && s.fields.iter().any(|(n, _)| n == field)
                    })
                    .map(|s| {
                        format!(
                            "field `{}` has an unknown base type that may be opaque struct `{}`",
                            field, s.name
                        )
                    }),
            },
        }
    }

    fn check_write(&self, mut base: Type, fields: &[String], span: Span) -> Result<(), Violation> {
        for field in fields {
            if let Some(message) = self.guard(&base, field) {
                return Err(Violation { message, span });
            }
            base = self.field_type(&base, field);
        }
        Ok(())
    }

    fn field_type(&self, base: &Type, field: &str) -> Type {
        let base = self.expand(base);
        let Some(decl) = head(&base).and_then(|n| self.structs.get(n)) else {
            return Type::Infer;
        };
        let map = bind(&decl.type_params, type_args(&base));
        decl.fields
            .iter()
            .find(|(n, _)| n == field)
            .map_or(Type::Infer, |(_, t)| substitute(t, &map))
    }

    fn may_move(&self, ty: &Type) -> bool {
        is_open(ty) || self.drops.is_move_only(&self.expand(ty))
    }

    fn generic_type(&self, name: &str, params: &[String], map: &BTreeMap<String, Type>) -> Type {
        if params.is_empty() {
            Type::Struct(name.to_string())
        } else {
            Type::Generic {
                name: name.to_string(),
                args: params
                    .iter()
                    .map(|p| map.get(p).cloned().unwrap_or(Type::Infer))
                    .collect(),
            }
        }
    }

    fn type_of(&self, expr: &Expr, locals: &Locals) -> Type {
        match &expr.kind {
            ExprKind::SpecInt(_) => Type::U64,
            ExprKind::Int(_) => Type::I64,
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Var(name) => locals
                .get(name)
                .cloned()
                .or_else(|| self.consts.get(name.as_str()).map(|t| (*t).clone()))
                .unwrap_or(Type::Infer),
            ExprKind::FieldAccess(base, field) => {
                self.field_type(&self.type_of(base, locals), field)
            }
            ExprKind::Index(base, _) => match self.expand(&self.type_of(base, locals)) {
                Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => *e,
                _ => Type::Infer,
            },
            ExprKind::Cast(_, ty) => ty.clone(),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if locals.contains_key(callee) {
                    return Type::Infer;
                }
                match callee.as_str() {
                    "bits_i64_to_u64" => return Type::U64,
                    "math.sqrt_f64" => return Type::F64,
                    "bits.popcount" | "bits.clz" | "bits.ctz" => return Type::I64,
                    "bits_u64_to_i64" => return Type::I64,
                    _ => {}
                }
                if matches!(callee.as_str(), "mem.take" | "mem.copy" | "mem.place") {
                    return type_args.first().cloned().unwrap_or(Type::Infer);
                }
                if callee == "slice.get" {
                    let base = args
                        .first()
                        .map_or(Type::Infer, |a| self.type_of(a, locals));
                    return match self.expand(&base) {
                        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => *e,
                        _ => Type::Infer,
                    };
                }
                if callee == "old" {
                    return args
                        .first()
                        .map_or(Type::Infer, |a| self.type_of(a, locals));
                }
                let Some(sig) = self.fns.get(callee.as_str()) else {
                    return Type::Infer;
                };
                let mut map = bind(&sig.type_params, type_args);
                for ((pty, _), arg) in sig.params.iter().zip(args) {
                    unify(pty, &self.type_of(arg, locals), &mut map);
                }
                substitute(&sig.ret, &map)
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let Some(decl) = self.structs.get(name.as_str()) else {
                    return self.expand(&Type::Struct(name.clone()));
                };
                let mut map = bind(&decl.type_params, type_args);
                for (fname, value) in fields {
                    if let Some((_, fty)) = decl.fields.iter().find(|(n, _)| n == fname) {
                        unify(fty, &self.type_of(value, locals), &mut map);
                    }
                }
                self.generic_type(name, &decl.type_params, &map)
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                let Some(decl) = self.enums.get(enum_name.as_str()) else {
                    return Type::Infer;
                };
                let mut map = bind(&decl.type_params, type_args);
                let pattern = decl.variants.iter().find(|v| &v.name == variant);
                if let (Some(p), Some(value)) = (pattern.and_then(|v| v.payload.as_ref()), payload)
                {
                    unify(p, &self.type_of(value, locals), &mut map);
                }
                self.generic_type(enum_name, &decl.type_params, &map)
            }
            ExprKind::ArrayLit(elems) => elems.first().map_or(Type::Infer, |e| {
                Type::Array(Box::new(self.type_of(e, locals)), elems.len())
            }),
            ExprKind::ArrayRepeat(e, n) => Type::Array(Box::new(self.type_of(e, locals)), *n),
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => {
                let t = self.block_tail_type(then_body, locals);
                if t != Type::Infer {
                    t
                } else {
                    self.block_tail_type(else_body, locals)
                }
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.type_of(scrutinee, locals);
                for arm in arms {
                    let mut arm_locals = locals.clone();
                    if let (Some(bind), Some(pat)) = (&arm.binding, &arm.pattern) {
                        if let ExprKind::EnumVariant { variant, .. } = &pat.kind {
                            let pty = self.variant_payload_type(&scr_ty, variant);
                            arm_locals.insert(bind.clone(), pty);
                        }
                    }
                    let t = self.block_tail_type(&arm.body, &arm_locals);
                    if t != Type::Infer {
                        return t;
                    }
                }
                Type::Infer
            }
            ExprKind::Try(inner) => match self.expand(&self.type_of(inner, locals)) {
                Type::Generic { name, args } => {
                    let base = name.rsplit("::").next().unwrap_or(&name);
                    let short = base.rsplit_once("__").map_or(base, |(_, s)| s);
                    if matches!(short, "Option" | "Result") {
                        args.into_iter().next().unwrap_or(Type::Infer)
                    } else {
                        Type::Infer
                    }
                }
                _ => Type::Infer,
            },
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                let recv_ty = self.expand(&self.type_of(receiver, locals));
                let suffix = format!("__m_{}", method);
                let mut found: Option<Type> = None;
                for (fname, sig) in &self.fns {
                    if !fname.ends_with(&suffix) {
                        continue;
                    }
                    let Some((pty0, _)) = sig.params.first() else {
                        continue;
                    };
                    let mut map = bind(&sig.type_params, type_args);
                    let mut probe = map.clone();
                    unify(pty0, &recv_ty, &mut probe);
                    let head_match = match (&recv_ty, pty0) {
                        (Type::Struct(a), Type::Struct(b))
                        | (Type::Enum(a), Type::Enum(b))
                        | (Type::Generic { name: a, .. }, Type::Generic { name: b, .. }) => a == b,
                        (a, b) if a == b => true,
                        (Type::TypeParam(_), Type::TypeParam(_)) => true,
                        _ => false,
                    };
                    if !head_match {
                        continue;
                    }
                    map = probe;
                    for ((pty, _), arg) in sig.params.iter().skip(1).zip(args) {
                        unify(pty, &self.type_of(arg, locals), &mut map);
                    }
                    let ret = substitute(&sig.ret, &map);
                    if found.is_some() {
                        return Type::Infer;
                    }
                    found = Some(ret);
                }
                found.unwrap_or(Type::Infer)
            }
            _ => Type::Infer,
        }
    }

    fn block_tail_type(&self, body: &[Stmt], locals: &Locals) -> Type {
        let mut local = locals.clone();
        let len = body.len();
        for (i, stmt) in body.iter().enumerate() {
            if i + 1 == len {
                if let StmtKind::Expr(e) = &stmt.kind {
                    return self.type_of(e, &local);
                }
                return Type::Infer;
            }
            match &stmt.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update: false,
                }
                | StmtKind::Let {
                    name, ty, value, ..
                } => {
                    let t = if *ty == Type::Infer {
                        self.type_of(value, &local)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), t);
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    let t = if *ty == Type::Infer {
                        let scr_ty = self.type_of(scrutinee, &local);
                        let mut res = Type::Infer;
                        for arm in arms {
                            let mut a_local = local.clone();
                            if let (Some(bind), Some(pat)) = (&arm.binding, &arm.pattern) {
                                if let ExprKind::EnumVariant { variant, .. } = &pat.kind {
                                    let pty = self.variant_payload_type(&scr_ty, variant);
                                    a_local.insert(bind.clone(), pty);
                                }
                            }
                            let bt = self.block_tail_type(&arm.body, &a_local);
                            if bt != Type::Infer {
                                res = bt;
                                break;
                            }
                        }
                        res
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), t);
                }
                _ => {}
            }
        }
        Type::Infer
    }

    fn variant_payload_type(&self, enum_ty: &Type, variant: &str) -> Type {
        let (ename, targs) = match self.expand(enum_ty) {
            Type::Enum(n) => (n, Vec::new()),
            Type::Generic { name, args } => (name, args),
            _ => return Type::Infer,
        };
        let Some(decl) = self.enums.get(ename.as_str()) else {
            return Type::Infer;
        };
        let map = bind(&decl.type_params, &targs);
        decl.variants
            .iter()
            .find(|v| v.name == variant)
            .and_then(|v| v.payload.as_ref())
            .map(|p| substitute(p, &map))
            .unwrap_or(Type::Infer)
    }

    /// Checks every field step of a place chain such as `v.buf.cap`.
    fn chain_violation(&self, expr: &Expr, locals: &Locals) -> Option<String> {
        match &expr.kind {
            ExprKind::FieldAccess(base, field) => self
                .guard(&self.type_of(base, locals), field)
                .or_else(|| self.chain_violation(base, locals)),
            ExprKind::Index(base, _) => self.chain_violation(base, locals),
            _ => None,
        }
    }

    fn expr(&self, expr: &Expr, mode: Mode, locals: &Locals) -> Result<(), Violation> {
        match &expr.kind {
            ExprKind::FieldAccess(base, _) => {
                if mode == Mode::Inout
                    || (mode == Mode::Move && self.may_move(&self.type_of(expr, locals)))
                {
                    if let Some(message) = self.chain_violation(expr, locals) {
                        return Err(Violation {
                            message,
                            span: expr.span,
                        });
                    }
                }
                self.expr(base, Mode::Read, locals)
            }
            ExprKind::Index(base, index) => {
                let inner = if mode == Mode::Inout
                    || (mode == Mode::Move && self.may_move(&self.type_of(expr, locals)))
                {
                    mode
                } else {
                    Mode::Read
                };
                self.expr(base, inner, locals)?;
                self.expr(index, Mode::Read, locals)
            }
            ExprKind::Call { callee, args, .. } => {
                let sig = self
                    .fns
                    .get(callee.as_str())
                    .filter(|_| !locals.contains_key(callee));
                let skip = usize::from(callee == "thread.spawn");
                for (i, arg) in args.iter().enumerate().skip(skip) {
                    let arg_mode = match sig.and_then(|s| s.params.get(i)) {
                        Some((_, Ownership::View)) => Mode::Read,
                        Some((_, Ownership::Inout)) => Mode::Inout,
                        _ if sig.is_none()
                            && !locals.contains_key(callee)
                            && is_proof_collection_call(callee) =>
                        {
                            Mode::Read
                        }
                        _ if matches!(callee.as_str(), "slice.from_array" | "mem.place")
                            && i == 0 =>
                        {
                            Mode::Inout
                        }
                        _ if matches!(
                            callee.as_str(),
                            "slice.set" | "slice.store_u8" | "slice.store_i64"
                        ) && i == 0 =>
                        {
                            Mode::Inout
                        }
                        _ if matches!(
                            callee.as_str(),
                            "old"
                                | "slice.len"
                                | "slice.get"
                                | "slice.sub"
                                | "slice.subslice"
                                | "slice.load_u8"
                        ) =>
                        {
                            Mode::Read
                        }
                        _ => Mode::Move,
                    };
                    self.expr(arg, arg_mode, locals)?;
                }
                Ok(())
            }
            ExprKind::StructLit { name, fields, .. } => {
                let ty = self.expand(&Type::Struct(name.clone()));
                if let Some(n) = head(&ty).filter(|n| self.foreign_opaque(n)) {
                    return Err(Violation {
                        message: format!(
                            "opaque struct `{}` can only be constructed by its defining crate",
                            n
                        ),
                        span: expr.span,
                    });
                }
                for (_, value) in fields {
                    self.expr(value, Mode::Move, locals)?;
                }
                Ok(())
            }
            ExprKind::EnumVariant { payload, .. } => match payload {
                Some(p) => self.expr(p, Mode::Move, locals),
                None => Ok(()),
            },
            ExprKind::ArrayLit(elems) => elems
                .iter()
                .try_for_each(|e| self.expr(e, Mode::Move, locals)),
            ExprKind::ArrayRepeat(e, _) | ExprKind::ArrayRepeatConst(e, _) => {
                self.expr(e, Mode::Move, locals)
            }
            ExprKind::BinOp(_, _, _) => {
                let mut stack = vec![expr];
                while let Some(cur) = stack.pop() {
                    if let ExprKind::BinOp(_, l, r) = &cur.kind {
                        stack.push(r);
                        stack.push(l);
                    } else {
                        self.expr(cur, Mode::Read, locals)?;
                    }
                }
                Ok(())
            }
            ExprKind::UnOp(_, x) | ExprKind::Cast(x, _) => self.expr(x, Mode::Read, locals),
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::Var(_)
            | ExprKind::NewResource { .. } => Ok(()),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let rty = self.expand(&self.type_of(receiver, locals));
                if matches!(rty, Type::Slice(_)) && matches!(method.as_str(), "len" | "is_empty") {
                    self.expr(receiver, Mode::Read, locals)?;
                    return args
                        .iter()
                        .try_for_each(|a| self.expr(a, Mode::Read, locals));
                }
                self.expr(receiver, Mode::Inout, locals)?;
                for a in args {
                    self.expr(a, Mode::Inout, locals)?;
                }
                Ok(())
            }
            ExprKind::Quantifier {
                lower,
                upper,
                binder,
                body,
                ..
            } => {
                self.expr(lower, Mode::Read, locals)?;
                self.expr(upper, Mode::Read, locals)?;
                let mut inner = locals.clone();
                inner.insert(binder.clone(), Type::I64);
                self.expr(body, Mode::Read, &inner)
            }
            ExprKind::Closure(c) => {
                let mut inner = locals.clone();
                for p in &c.params {
                    inner.insert(p.name.clone(), p.ty.clone().unwrap_or(Type::Infer));
                }
                match &c.body {
                    ClosureBody::Expr(e) => self.expr(e, Mode::Move, &inner),
                    ClosureBody::Block(body) => self.stmts(body, Mode::Move, &mut inner),
                }
            }
            ExprKind::Try(x) => self.expr(x, Mode::Move, locals),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond, Mode::Read, locals)?;
                let mut then_locals = locals.clone();
                self.stmts(then_body, mode, &mut then_locals)?;
                let mut else_locals = locals.clone();
                self.stmts(else_body, mode, &mut else_locals)
            }
            ExprKind::MatchExpr { scrutinee, arms } => self.arms(scrutinee, arms, mode, locals),
        }
    }

    fn arms(
        &self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        ret_mode: Mode,
        locals: &Locals,
    ) -> Result<(), Violation> {
        self.expr(
            scrutinee,
            if arms.iter().any(|a| a.inout) {
                Mode::Inout
            } else {
                Mode::Move
            },
            locals,
        )?;
        let scrutinee_ty = self.expand(&self.type_of(scrutinee, locals));
        let decl = head(&scrutinee_ty).and_then(|n| self.enums.get(n));
        for arm in arms {
            let mut inner = locals.clone();
            if let Some(name) = &arm.binding {
                let payload = decl.and_then(|decl| {
                    let ExprKind::EnumVariant { variant, .. } = &arm.pattern.as_ref()?.kind else {
                        return None;
                    };
                    let v = decl.variants.iter().find(|v| &v.name == variant)?;
                    let map = bind(&decl.type_params, type_args(&scrutinee_ty));
                    v.payload.as_ref().map(|p| substitute(p, &map))
                });
                inner.insert(name.clone(), payload.unwrap_or(Type::Infer));
            }
            self.stmts(&arm.body, ret_mode, &mut inner)?;
        }
        Ok(())
    }

    fn stmts(&self, stmts: &[Stmt], ret_mode: Mode, locals: &mut Locals) -> Result<(), Violation> {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update,
                } => {
                    self.expr(value, Mode::Read, locals)?;
                    if *update {
                        continue;
                    }
                    locals.insert(
                        name.clone(),
                        if *ty == Type::Infer {
                            self.type_of(value, locals)
                        } else {
                            ty.clone()
                        },
                    );
                }
                StmtKind::Let {
                    name,
                    ownership,
                    ty,
                    value,
                    ..
                } => {
                    let mode = match ownership {
                        Ownership::View => Mode::Read,
                        Ownership::Inout => Mode::Inout,
                        Ownership::Own | Ownership::Copy => Mode::Move,
                    };
                    self.expr(value, mode, locals)?;
                    let actual = self.type_of(value, locals);
                    let guessed = matches!(ty, Type::Infer | Type::I64);
                    let bound = if actual != Type::Infer && (guessed || !is_open(&actual)) {
                        actual
                    } else if *ty == Type::I64 && !matches!(value.kind, ExprKind::Int(_)) {
                        Type::Infer
                    } else {
                        ty.clone()
                    };
                    locals.insert(name.clone(), bound);
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.arms(scrutinee, arms, ret_mode, locals)?;
                    let bound = if *ty == Type::Infer {
                        let scr_ty = self.type_of(scrutinee, locals);
                        let mut arm_ty: Option<Type> = None;
                        for arm in arms {
                            let mut a_local = locals.clone();
                            if let (Some(bind), Some(pat)) = (&arm.binding, &arm.pattern) {
                                if let ExprKind::EnumVariant { variant, .. } = &pat.kind {
                                    let pty = self.variant_payload_type(&scr_ty, variant);
                                    a_local.insert(bind.clone(), pty);
                                }
                            }
                            let bt = self.block_tail_type(&arm.body, &a_local);
                            if bt != Type::Infer {
                                match &arm_ty {
                                    None => arm_ty = Some(bt),
                                    Some(prev) if *prev != bt => {
                                        arm_ty = Some(Type::Infer);
                                        break;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        arm_ty.unwrap_or(Type::Infer)
                    } else if *ty == Type::I64 {
                        Type::Infer
                    } else {
                        ty.clone()
                    };
                    locals.insert(name.clone(), bound);
                }
                StmtKind::Assign { value, .. } => self.expr(value, Mode::Move, locals)?,
                StmtKind::FieldAssign {
                    target,
                    fields,
                    value,
                } => {
                    let base = locals.get(target).cloned().unwrap_or(Type::Infer);
                    self.check_write(base, fields, stmt.span)?;
                    self.expr(value, Mode::Move, locals)?;
                }
                StmtKind::PlaceAssign { target, value } => {
                    self.expr(target, Mode::Inout, locals)?;
                    self.expr(value, Mode::Move, locals)?;
                }
                StmtKind::IndexAssign {
                    array,
                    fields,
                    index,
                    value,
                } => {
                    self.expr(index, Mode::Read, locals)?;
                    if !fields.is_empty() {
                        let base = match self.expand(locals.get(array).unwrap_or(&Type::Infer)) {
                            Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => *e,
                            _ => Type::Infer,
                        };
                        self.check_write(base, fields, stmt.span)?;
                    }
                    self.expr(value, Mode::Move, locals)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, Mode::Read, locals)?;
                    self.stmts(then_body, ret_mode, &mut locals.clone())?;
                    self.stmts(else_body, ret_mode, &mut locals.clone())?;
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.arms(scrutinee, arms, ret_mode, locals)?
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    let mut test_locals = locals.clone();
                    self.stmts(test_prefix, ret_mode, &mut test_locals)?;
                    self.expr(cond, Mode::Read, &test_locals)?;
                    self.stmts(body, ret_mode, &mut locals.clone())?;
                }
                StmtKind::Return(e) => self.expr(e, ret_mode, locals)?,
                StmtKind::Expr(e) => self.expr(e, Mode::Move, locals)?,
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        Ok(())
    }

    fn check_resolved(
        &self,
        prog: &Program,
        own_extern_fns: &[ExternFnDecl],
    ) -> Result<(), Violation> {
        for f in &prog.functions {
            if f.crate_name != self.crate_name {
                continue;
            }
            let mut locals: Locals = f
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect();
            let ret_mode = match f.ret_ownership {
                Ownership::View => Mode::Read,
                Ownership::Inout => Mode::Inout,
                Ownership::Own | Ownership::Copy => Mode::Move,
            };
            self.stmts(&f.body, ret_mode, &mut locals)?;
        }
        for d in &prog.drops {
            if d.crate_name != self.crate_name {
                continue;
            }
            let params: BTreeSet<&String> = d.type_params.iter().collect();
            let ty = if params.is_empty() {
                Type::Struct(d.type_name.clone())
            } else {
                Type::Generic {
                    name: d.type_name.clone(),
                    args: d.type_params.iter().cloned().map(Type::TypeParam).collect(),
                }
            };
            let mut locals = Locals::from([(d.self_name.clone(), ty)]);
            self.stmts(&d.body, Mode::Move, &mut locals)?;
        }
        for s in &prog.structs {
            if s.crate_name != self.crate_name {
                continue;
            }
            for value in s.defaults.iter().flatten() {
                self.expr(value, Mode::Move, &Locals::new())?;
            }
            let mut locals = Locals::new();
            for ((name, ty), range) in s.fields.iter().zip(&s.field_ranges) {
                if let Some(range) = range {
                    self.expr(range, Mode::Read, &locals)?;
                }
                locals.insert(name.clone(), ty.clone());
            }
        }
        let imports = own_extern_fns
            .iter()
            .map(|d| ("extern declaration", &d.name, &d.params, &d.ret_ty, d.span));
        let exports = prog
            .functions
            .iter()
            .filter(|f| f.is_extern_c && f.crate_name == self.crate_name)
            .map(|f| ("exported C function", &f.name, &f.params, &f.ret_ty, f.span));
        for (kind, name, params, ret, span) in imports.chain(exports) {
            let crossing = params.iter().map(|p| (&p.ty, p.span)).chain([(ret, span)]);
            for (ty, span) in crossing {
                if let Some(opaque) = self.mentions_foreign_opaque(ty) {
                    return Err(Violation {
                        message: format!(
                            "{kind} '{name}' would let foreign code construct opaque struct `{opaque}`"
                        ),
                        span,
                    });
                }
            }
        }
        Ok(())
    }
}
