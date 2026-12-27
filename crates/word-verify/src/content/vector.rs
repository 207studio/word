use super::Operation;
use crate::array_ssa::flat_element;
use crate::summary::field_path;
use crate::UnitCx;
use word_ast::ast::*;

pub(super) fn var(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Var(n) if n == name)
}

pub(super) fn field(e: &Expr, root: &str, name: &str) -> bool {
    matches!(&e.kind, ExprKind::FieldAccess(b, n) if n == name && var(b, root))
}

pub(super) fn int(e: &Expr, value: i64) -> bool {
    matches!(e.kind, ExprKind::Int(v) if v == value)
}

pub(super) fn binary(e: &Expr, op: BinOp) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::BinOp(kind, a, b) if *kind == op => Some((a, b)),
        _ => None,
    }
}

pub(super) fn binding(stmt: &Stmt) -> Option<(&str, &Expr)> {
    match &stmt.kind {
        StmtKind::Let { name, value, .. } => Some((name, value)),
        _ => None,
    }
}

pub(super) fn written<'a>(stmt: &'a Stmt, root: &str, name: &str) -> Option<&'a Expr> {
    match &stmt.kind {
        StmtKind::FieldAssign {
            target,
            fields,
            value,
        } if target == root && matches!(fields.as_slice(), [f] if f == name) => Some(value),
        _ => None,
    }
}

pub(super) fn primitive<'a>(e: &'a Expr, operation: &str, types: &[Type]) -> Option<&'a [Expr]> {
    match &e.kind {
        ExprKind::Call {
            callee,
            args,
            type_args,
        } if callee == operation && type_args == types => Some(args),
        _ => None,
    }
}

fn scaled<'a>(e: &'a Expr, element: &Type) -> Option<&'a Expr> {
    let (index, stride) = binary(e, BinOp::Mul)?;
    primitive(stride, "mem.size_of", std::slice::from_ref(element))?
        .is_empty()
        .then_some(index)
}

pub(super) fn distinct(f: &FnDecl, names: &[&str]) -> bool {
    names
        .iter()
        .enumerate()
        .all(|(i, name)| !names[..i].contains(name) && f.params.iter().all(|p| p.name != *name))
}

impl UnitCx<'_, '_> {
    pub(super) fn vector_element(&self, owner: &str, ty: &Type) -> Option<Type> {
        let buffer = self.resolve_field_chain_type(ty, &["buf".into()])?;
        self.buffer_element(owner, &buffer)
    }

    pub(super) fn buffer_element(&self, owner: &str, ty: &Type) -> Option<Type> {
        let (name, args) = match ty {
            Type::Struct(name) => (name, &[][..]),
            Type::Generic { name, args } => (name, args.as_slice()),
            _ => return None,
        };
        let decl = self.types.struct_decl(owner, name)?;
        let origin = decl.mono_origin.as_ref().unwrap_or(name);
        if decl.crate_name != "std-alloc"
            || !decl.is_opaque
            || !matches!(origin.as_str(), "RawBuf" | "std_alloc__RawBuf")
            || !["ptr", "cap", "init"].iter().all(|expected| {
                decl.fields
                    .iter()
                    .any(|(name, ty)| name == expected && *ty == Type::I64)
            })
        {
            return None;
        }
        let element = match args {
            [item] => item.clone(),
            [] => match name.strip_prefix(origin)?.strip_prefix("__")? {
                "bool" => Type::Bool,
                "i64" => Type::I64,
                "u8" => Type::U8,
                suffix => Type::from_contextual_numeric(suffix)?,
            },
            _ => return None,
        };
        flat_element(&element).then_some(element)
    }

    fn scalar_computation(&self, f: &FnDecl, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Var(_) | ExprKind::Int(_) | ExprKind::Unit => true,
            ExprKind::FieldAccess(base, _) | ExprKind::UnOp(_, base) => {
                self.scalar_computation(f, base)
            }
            ExprKind::BinOp(_, l, r) => {
                self.scalar_computation(f, l) && self.scalar_computation(f, r)
            }
            ExprKind::Call { callee, args, .. } => {
                matches!(callee.as_str(), "mem.size_of" | "rt.trap") && args.is_empty()
                    || self.resolve_callee_sig(f, callee).is_some_and(|g| {
                        g.crate_name == "std-alloc"
                            && g.effects.is_empty()
                            && g.ret_ownership == Ownership::Copy
                            && g.ret_ty.is_integer()
                            && g.params
                                .iter()
                                .all(|p| p.ty.is_integer() && p.ownership == Ownership::Copy)
                            && args.iter().all(|arg| self.scalar_computation(f, arg))
                    })
            }
            _ => false,
        }
    }

    fn preserves_allocation(&self, f: &FnDecl, stmts: &[Stmt], receiver: &str) -> bool {
        stmts.iter().all(|s| match &s.kind {
            StmtKind::Let {
                name,
                value,
                ownership: Ownership::Copy,
                ..
            }
            | StmtKind::Assign { name, value } => {
                name != receiver && !var(value, receiver) && self.scalar_computation(f, value)
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => self.scalar_computation(f, e),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.scalar_computation(f, cond)
                    && self.preserves_allocation(f, then_body, receiver)
                    && self.preserves_allocation(f, else_body, receiver)
            }
            _ => false,
        })
    }

    fn preserves_prefix(&self, f: &FnDecl, element: &Type) -> Option<()> {
        let [buffer, need] = f.params.as_slice() else {
            return None;
        };
        let b = &buffer.name;
        if buffer.ownership != Ownership::Inout
            || need.ty != Type::I64
            || f.crate_name != "std-alloc"
        {
            return None;
        }
        let [prefix @ .., bytes, branch, capacity] = f.body.as_slice() else {
            return None;
        };
        let (size, count) = binding(bytes)?;
        let ExprKind::Var(grown) = &scaled(count, element)?.kind else {
            return None;
        };
        let StmtKind::If {
            cond,
            then_body,
            else_body,
        } = &branch.kind
        else {
            return None;
        };
        let (cap, zero) = binary(cond, BinOp::Gt)?;
        let ([reallocate], [allocate]) = (then_body.as_slice(), else_body.as_slice()) else {
            return None;
        };
        let [ptr, old_bytes, new_bytes] =
            primitive(written(reallocate, b, "ptr")?, "mem.realloc", &[])?
        else {
            return None;
        };
        let [initial_bytes] = primitive(written(allocate, b, "ptr")?, "mem.alloc", &[])? else {
            return None;
        };
        (self.preserves_allocation(f, prefix, b)
            && size != b
            && size != grown
            && field(cap, b, "cap")
            && int(zero, 0)
            && field(ptr, b, "ptr")
            && field(scaled(old_bytes, element)?, b, "cap")
            && var(new_bytes, size)
            && var(initial_bytes, size)
            && var(written(capacity, b, "cap")?, grown))
        .then_some(())
    }

    pub(super) fn buffer_operation(&self, f: &FnDecl, element: &Type) -> Option<Operation> {
        let (buffer, params) = f.params.split_first()?;
        let b = &buffer.name;
        let types = std::slice::from_ref(element);
        if f.crate_name != "std-alloc" || f.ret_ownership != Ownership::Copy {
            return None;
        }
        match (buffer.ownership, params, f.body.as_slice()) {
            (
                Ownership::View,
                [i],
                [Stmt {
                    kind: StmtKind::Return(read),
                    ..
                }],
            ) if i.ty == Type::I64 && f.ret_ty == *element => {
                let [ptr, offset] = primitive(read, "mem.copy", types)? else {
                    return None;
                };
                (field(ptr, b, "ptr") && var(scaled(offset, element)?, &i.name))
                    .then_some(Operation::Get)
            }
            (Ownership::Inout, [i, v], [offset, take, put, result])
                if i.ty == Type::I64 && v.ty == *element && f.ret_ty == *element =>
            {
                let (at, distance) = binding(offset)?;
                let (old, read) = binding(take)?;
                let [ptr, index] = primitive(read, "mem.take", types)? else {
                    return None;
                };
                let (StmtKind::Expr(write), StmtKind::Return(ret)) = (&put.kind, &result.kind)
                else {
                    return None;
                };
                let [dst, addr, value] = primitive(write, "mem.put", types)? else {
                    return None;
                };
                (distinct(f, &[at, old])
                    && var(scaled(distance, element)?, &i.name)
                    && field(ptr, b, "ptr")
                    && var(index, at)
                    && field(dst, b, "ptr")
                    && var(addr, at)
                    && var(value, &v.name)
                    && var(ret, old))
                .then_some(Operation::Replace)
            }
            (Ownership::Inout, [v], [end, check, put, update])
                if v.ty == *element && f.ret_ty == Type::Unit =>
            {
                let (index, len) = binding(end)?;
                let StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } = &check.kind
                else {
                    return None;
                };
                let (pos, cap) = binary(cond, BinOp::Eq)?;
                let [Stmt {
                    kind: StmtKind::Expr(call),
                    ..
                }] = then_body.as_slice()
                else {
                    return None;
                };
                let ExprKind::Call { args, .. } = &call.kind else {
                    return None;
                };
                let [target, need] = args.as_slice() else {
                    return None;
                };
                let reserve = self.resolve_call_sig(f, call)?;
                if reserve.params.first()?.ty != buffer.ty
                    || reserve.params.get(1)?.ownership != Ownership::Copy
                {
                    return None;
                }
                self.preserves_prefix(&reserve, element)?;
                let StmtKind::Expr(write) = &put.kind else {
                    return None;
                };
                let [dst, offset, value] = primitive(write, "mem.put", types)? else {
                    return None;
                };
                let next =
                    |e| binary(e, BinOp::Add).is_some_and(|(i, one)| var(i, index) && int(one, 1));
                (distinct(f, &[index])
                    && field(len, b, "init")
                    && var(pos, index)
                    && field(cap, b, "cap")
                    && else_body.is_empty()
                    && var(target, b)
                    && next(need)
                    && field(dst, b, "ptr")
                    && var(scaled(offset, element)?, index)
                    && var(value, &v.name)
                    && next(written(update, b, "init")?))
                .then_some(Operation::Push)
            }
            (
                Ownership::Inout,
                [],
                [update, Stmt {
                    kind: StmtKind::Return(read),
                    ..
                }],
            ) if f.ret_ty == *element => {
                let (len, one) = binary(written(update, b, "init")?, BinOp::Sub)?;
                let [ptr, offset] = primitive(read, "mem.take", types)? else {
                    return None;
                };
                (field(len, b, "init")
                    && int(one, 1)
                    && field(ptr, b, "ptr")
                    && field(scaled(offset, element)?, b, "init"))
                .then_some(Operation::Pop)
            }
            _ => None,
        }
    }

    pub(super) fn vector_operation(&self, f: &FnDecl) -> Option<Operation> {
        let (receiver, params) = f.params.split_first()?;
        if f.crate_name != "std-collections" || f.ret_ownership != Ownership::Copy {
            return None;
        }
        enum Use {
            Return,
            Effect,
            Discard,
            Optional,
        }
        let ptr = |expr: &Expr| field(expr, &receiver.name, "buf");
        let (call, result) = match f.body.as_slice() {
            [s] => match &s.kind {
                StmtKind::Return(e) => (e, Use::Return),
                StmtKind::Expr(e) => (e, Use::Effect),
                StmtKind::Let { value, .. } => (value, Use::Discard),
                _ => return None,
            },
            [check, load, ret] if params.is_empty() => {
                let StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } = &check.kind
                else {
                    return None;
                };
                let (len, zero) = binary(cond, BinOp::Eq)?;
                let [Stmt {
                    kind: StmtKind::Return(empty),
                    ..
                }] = then_body.as_slice()
                else {
                    return None;
                };
                let (name, read) = binding(load)?;
                let StmtKind::Return(some) = &ret.kind else {
                    return None;
                };
                if field_path(len)? != format!("{}.buf.init", receiver.name)
                    || !int(zero, 0)
                    || !else_body.is_empty()
                    || !matches!(&empty.kind, ExprKind::EnumVariant {variant,payload:None,..} if variant == "None")
                    || !matches!(&some.kind, ExprKind::EnumVariant {variant,payload:Some(v),..} if variant == "Some" && var(v,name))
                {
                    return None;
                }
                (read, Use::Optional)
            }
            _ => return None,
        };
        let ExprKind::Call { args, .. } = &call.kind else {
            return None;
        };
        let (target, actual) = args.split_first()?;
        if !ptr(target)
            || actual.len() != params.len()
            || !actual.iter().zip(params).all(|(a, p)| var(a, &p.name))
        {
            return None;
        }
        let raw = self.resolve_call_sig(f, call)?;
        let (buffer, inputs) = raw.params.split_first()?;
        if buffer.ownership != receiver.ownership
            || !inputs
                .iter()
                .map(|p| &p.ty)
                .eq(params.iter().map(|p| &p.ty))
        {
            return None;
        }
        let item = match result {
            Use::Discard | Use::Effect => &inputs.last()?.ty,
            _ => &raw.ret_ty,
        };
        if *item != self.vector_element(&f.crate_name, &receiver.ty)?
            || self.resolve_field_chain_type(&receiver.ty, &[String::from("buf")])? != buffer.ty
        {
            return None;
        }
        match (result, self.buffer_operation(&raw, item)?) {
            (Use::Return, op @ (Operation::Get | Operation::Replace)) if f.ret_ty == *item => {
                Some(op)
            }
            (Use::Discard, Operation::Replace) if f.ret_ty == Type::Unit => Some(Operation::Set),
            (Use::Effect, Operation::Push) if f.ret_ty == Type::Unit => Some(Operation::Push),
            (Use::Optional, Operation::Pop) => Some(Operation::Pop),
            _ => None,
        }
    }
}
