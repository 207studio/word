use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::*;
use word_ast::sourcemap::SourceMap;

use crate::graph::WorkspaceGraph;
use crate::resolve::ResolvedCrate;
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
    fns: BTreeMap<&'a str, Sig>,
    methods: BTreeMap<(String, String), Vec<Ownership>>,
    iface_methods: BTreeMap<String, Vec<Vec<Ownership>>>,
    drops: DropInfo,
    any_opaque: bool,
}

type Locals = BTreeMap<String, Type>;

struct Violation {
    message: String,
    span: Span,
}

/// Rejects every construction or mutation of an opaque struct outside its defining crate.
/// Anything whose type cannot be established is treated as possibly opaque.
pub(crate) fn check_crate(
    crate_name: &str,
    own: &Program,
    graph: &WorkspaceGraph,
    resolved: &BTreeMap<String, ResolvedCrate>,
    source_map: &SourceMap,
    any_opaque: bool,
) -> Result<(), PkgError> {
    if !any_opaque {
        return Ok(());
    }
    let mut programs: Vec<&Program> = graph
        .transitive_closure(crate_name)?
        .iter()
        .filter(|c| c.as_str() != crate_name)
        .filter_map(|c| resolved.get(c).map(|r| &r.own_program))
        .collect();
    programs.push(own);
    let env = Env::new(crate_name, &programs, any_opaque);
    env.check_program(own).map_err(|v| {
        let mut err = PkgError::new(PkgErrorCode::OpaqueViolation, v.message)
            .with_crate(crate_name)
            .with_hint("use the functions exported by the crate that defines the opaque struct");
        if let Some((_, path)) = source_map.get(v.span.file_id) {
            err = err.with_file(path);
        }
        err.line = Some(v.span.line as usize);
        err.col = Some(v.span.col as usize);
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
    fn new(crate_name: &'a str, programs: &[&'a Program], any_opaque: bool) -> Self {
        let mut all = Program::default();
        for p in programs {
            all.structs.extend(p.structs.iter().cloned());
            all.enums.extend(p.enums.iter().cloned());
            all.drops.extend(p.drops.iter().cloned());
        }
        let mut env = Env {
            crate_name,
            structs: BTreeMap::new(),
            enums: BTreeMap::new(),
            aliases: BTreeMap::new(),
            consts: BTreeMap::new(),
            fns: BTreeMap::new(),
            methods: BTreeMap::new(),
            iface_methods: BTreeMap::new(),
            drops: DropInfo::new(&all),
            any_opaque,
        };
        for &p in programs {
            env.structs
                .extend(p.structs.iter().map(|s| (s.name.as_str(), s)));
            env.enums
                .extend(p.enums.iter().map(|e| (e.name.as_str(), e)));
            env.aliases
                .extend(p.type_aliases.iter().map(|a| (a.name.as_str(), &a.base)));
            env.consts
                .extend(p.consts.iter().map(|c| (c.name.as_str(), &c.ty)));
            for iface in &p.ifaces {
                for m in &iface.methods {
                    let owns: Vec<Ownership> = m.params.iter().map(|p| p.ownership).collect();
                    env.iface_methods
                        .entry(m.name.clone())
                        .or_default()
                        .push(owns);
                }
            }
            for f in &p.functions {
                let owns: Vec<Ownership> = f.params.iter().map(|p| p.ownership).collect();
                if let (Some(ref owner), Some(ref mname)) = (&f.method_of, &f.method_name) {
                    env.methods
                        .insert((owner.clone(), mname.clone()), owns);
                }
                env.fns.insert(
                    &f.name,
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
            for f in &p.extern_fns {
                env.fns.insert(
                    &f.name,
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
        let mut visiting = BTreeSet::new();
        self.mentions_foreign_opaque_rec(ty, &mut visiting)
    }

    fn mentions_foreign_opaque_rec(
        &self,
        ty: &Type,
        visiting: &mut BTreeSet<String>,
    ) -> Option<String> {
        let ty = self.expand(ty);
        if let Some(name) = head(&ty) {
            if self.foreign_opaque(name) {
                return Some(name.to_string());
            }
        }
        match &ty {
            Type::Slice(e) | Type::Array(e, _) | Type::NamedArray(e, _) => {
                self.mentions_foreign_opaque_rec(e, visiting)
            }
            Type::Struct(name) => {
                if !visiting.insert(name.clone()) {
                    return None;
                }
                self.structs.get(name.as_str()).and_then(|s| {
                    s.fields
                        .iter()
                        .find_map(|(_, fty)| self.mentions_foreign_opaque_rec(fty, visiting))
                })
            }
            Type::Enum(name) => {
                if !visiting.insert(name.clone()) {
                    return None;
                }
                self.enums.get(name.as_str()).and_then(|e| {
                    e.variants.iter().find_map(|v| {
                        v.payload
                            .as_ref()
                            .and_then(|pty| self.mentions_foreign_opaque_rec(pty, visiting))
                    })
                })
            }
            Type::Generic { name, args } => {
                if let Some(found) = args
                    .iter()
                    .find_map(|a| self.mentions_foreign_opaque_rec(a, visiting))
                {
                    return Some(found);
                }
                let key = ty.display();
                if !visiting.insert(key) {
                    return None;
                }
                if let Some(s) = self.structs.get(name.as_str()) {
                    let map = bind(&s.type_params, args);
                    return s.fields.iter().find_map(|(_, fty)| {
                        let cty = substitute(fty, &map);
                        self.mentions_foreign_opaque_rec(&cty, visiting)
                    });
                }
                if let Some(e) = self.enums.get(name.as_str()) {
                    let map = bind(&e.type_params, args);
                    return e.variants.iter().find_map(|v| {
                        v.payload.as_ref().and_then(|pty| {
                            let cty = substitute(pty, &map);
                            self.mentions_foreign_opaque_rec(&cty, visiting)
                        })
                    });
                }
                None
            }
            _ => None,
        }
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
                if matches!(callee.as_str(), "mem.take" | "mem.copy" | "mem.place") {
                    return type_args.first().cloned().unwrap_or(Type::Infer);
                }
                if callee == "slice.get" {
                    let base = args.first().map_or(Type::Infer, |a| self.type_of(a, locals));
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
                StmtKind::Let { name, ty, value, .. } => {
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
                let sig = self.fns.get(callee.as_str());
                let skip = usize::from(callee == "thread.spawn");
                for (i, arg) in args.iter().enumerate().skip(skip) {
                    let arg_mode = match sig.and_then(|s| s.params.get(i)) {
                        Some((_, Ownership::View)) => Mode::Read,
                        Some((_, Ownership::Inout)) => Mode::Inout,
                        _ if matches!(callee.as_str(), "slice.from_array" | "mem.place") && i == 0 => Mode::Inout,
                        _ if matches!(callee.as_str(), "slice.set" | "slice.store_u8" | "slice.store_i64") && i == 0 => Mode::Inout,
                        _ if matches!(
                            callee.as_str(),
                            "old" | "slice.len" | "slice.get" | "slice.sub" | "slice.subslice" | "slice.load_u8"
                        ) => Mode::Read,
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
            ExprKind::BinOp(_, l, r) => {
                self.expr(l, Mode::Read, locals)?;
                self.expr(r, Mode::Read, locals)
            }
            ExprKind::UnOp(_, x) | ExprKind::Cast(x, _) => self.expr(x, Mode::Read, locals),
            ExprKind::Int(_)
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
                    return args.iter().try_for_each(|a| self.expr(a, Mode::Read, locals));
                }
                let owner_key = match &rty {
                    Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => Some(n.clone()),
                    Type::Infer => None,
                    other => Some(other.display()),
                };
                let own_to_mode = |o: Ownership| match o {
                    Ownership::View => Mode::Read,
                    Ownership::Inout => Mode::Inout,
                    Ownership::Copy | Ownership::Own => Mode::Move,
                };
                let stricter = |a: Mode, b: Mode| match (a, b) {
                    (Mode::Inout, _) | (_, Mode::Inout) => Mode::Inout,
                    (Mode::Move, _) | (_, Mode::Move) => Mode::Move,
                    _ => Mode::Read,
                };
                let mode_at = |idx: usize| -> Mode {
                    if let Some(ref ok) = owner_key {
                        if let Some(owns) = self.methods.get(&(ok.clone(), method.clone())) {
                            return owns.get(idx).copied().map(own_to_mode).unwrap_or(Mode::Inout);
                        }
                    }
                    let mut found: Option<Mode> = None;
                    if let Some(list) = self.iface_methods.get(method) {
                        for owns in list {
                            if owns.len() == args.len() + 1 {
                                let m = own_to_mode(owns[idx]);
                                found = Some(found.map_or(m, |prev| stricter(prev, m)));
                            }
                        }
                    }
                    found.unwrap_or(Mode::Inout)
                };
                self.expr(receiver, mode_at(0), locals)?;
                for (i, a) in args.iter().enumerate() {
                    self.expr(a, mode_at(i + 1), locals)?;
                }
                Ok(())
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
        self.expr(scrutinee, Mode::Move, locals)?;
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
                    let bound = if *ty == Type::I64 {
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
                    let mut base = locals.get(target).cloned().unwrap_or(Type::Infer);
                    for field in fields {
                        if let Some(message) = self.guard(&base, field) {
                            return Err(Violation {
                                message,
                                span: stmt.span,
                            });
                        }
                        base = self.field_type(&base, field);
                    }
                    self.expr(value, Mode::Move, locals)?;
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index, Mode::Read, locals)?;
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
                StmtKind::While { cond, body, .. } => {
                    self.expr(cond, Mode::Read, locals)?;
                    self.stmts(body, ret_mode, &mut locals.clone())?;
                }
                StmtKind::Return(e) => self.expr(e, ret_mode, locals)?,
                StmtKind::Expr(e) => self.expr(e, Mode::Move, locals)?,
                StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
            }
        }
        Ok(())
    }

    fn check_program(&self, own: &Program) -> Result<(), Violation> {
        for f in &own.functions {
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
        for d in &own.drops {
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
        for s in &own.structs {
            for value in s.defaults.iter().flatten() {
                self.expr(value, Mode::Move, &Locals::new())?;
            }
        }
        for d in &own.extern_fns {
            let escaping = d
                .params
                .iter()
                .filter(|p| p.ownership == Ownership::Inout)
                .map(|p| (&p.ty, p.span))
                .chain([(&d.ret_ty, d.span)]);
            for (ty, span) in escaping {
                if let Some(name) = self.mentions_foreign_opaque(ty) {
                    return Err(Violation {
                        message: format!(
                            "extern declaration '{}' would let foreign code construct opaque struct `{}`",
                            d.name, name
                        ),
                        span,
                    });
                }
            }
        }
        Ok(())
    }
}
