use std::collections::HashMap;
use word_ast::{BinOp, Ownership};
use word_hir::{
    HirCallTarget, HirDrop, HirExpr, HirExprKind, HirFn, HirStmt, HirStmtKind, HirStruct, HirTy,
    HirVarRef, IntrinsicKind, LocalId,
};
use word_own::HirPath;

type Field = usize;

pub(super) struct Element {
    pub binding: HirPath,
    pub ty: HirTy,
    pointer: Field,
    count: Option<Field>,
}

#[derive(Clone, PartialEq, Eq)]
enum Value {
    Bool(bool),
    Guard(Field, bool),
    Int(i64),
    Field(Field),
    Width(HirTy),
    Bytes(Field, HirTy),
    Remaining,
    Index,
    Offset(HirTy),
}

pub(super) fn local(expr: &HirExpr) -> Option<LocalId> {
    match expr.kind {
        HirExprKind::Var {
            res: HirVarRef::Local(id),
            ..
        } => Some(id),
        _ => None,
    }
}

struct Values<'a> {
    owner: &'a HirStruct,
    receiver: LocalId,
    locals: HashMap<LocalId, Value>,
}

impl<'a> Values<'a> {
    fn new(owner: &'a HirStruct, receiver: LocalId) -> Self {
        Self {
            owner,
            receiver,
            locals: HashMap::new(),
        }
    }

    fn field(&self, name: &str) -> Option<Field> {
        self.owner
            .fields
            .iter()
            .position(|(field, ty)| field == name && ty == &HirTy::I64)
    }

    fn read(&self, expr: &HirExpr) -> Option<Value> {
        if expr.ty == HirTy::Bool {
            return match &expr.kind {
                HirExprKind::Bool(b) => Some(Value::Bool(*b)),
                HirExprKind::Var { .. } => self.locals.get(&local(expr)?).cloned(),
                _ => match self.comparison(expr)? {
                    (Value::Int(0), BinOp::Lt | BinOp::Ne, Value::Field(field))
                    | (Value::Field(field), BinOp::Ne, Value::Int(0)) => {
                        Some(Value::Guard(field, true))
                    }
                    (Value::Int(0), BinOp::Eq, Value::Field(field))
                    | (Value::Field(field), BinOp::Eq, Value::Int(0)) => {
                        Some(Value::Guard(field, false))
                    }
                    _ => None,
                },
            };
        }
        if expr.ty != HirTy::I64 {
            return None;
        }
        match &expr.kind {
            HirExprKind::Int(n) => Some(Value::Int(*n)),
            HirExprKind::Var { .. } => self.locals.get(&local(expr)?).cloned(),
            HirExprKind::FieldAccess(base, name)
                if local(base) == Some(self.receiver)
                    && matches!(&base.ty, HirTy::Struct(id, args) if *id == self.owner.def && args.is_empty()) =>
            {
                Some(Value::Field(self.field(name)?))
            }
            HirExprKind::Call {
                target: HirCallTarget::Intrinsic(IntrinsicKind::MemSizeOf, _, types),
                args,
            } if args.is_empty() && types.len() == 1 => Some(Value::Width(types[0].clone())),
            HirExprKind::BinOp(BinOp::Sub, a, b)
                if self.read(a)? == Value::Remaining && self.read(b)? == Value::Int(1) =>
            {
                Some(Value::Index)
            }
            HirExprKind::BinOp(BinOp::Mul, a, b) => match (self.read(a)?, self.read(b)?) {
                (Value::Width(ty), Value::Field(n)) | (Value::Field(n), Value::Width(ty)) => {
                    Some(Value::Bytes(n, ty))
                }
                (Value::Width(ty), Value::Index) | (Value::Index, Value::Width(ty)) => {
                    Some(Value::Offset(ty))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn bind(&mut self, id: LocalId, value: &HirExpr) -> Option<()> {
        let value = self.read(value)?;
        self.locals.insert(id, value);
        Some(())
    }

    fn address(&self, args: &[HirExpr]) -> Option<(Field, Value)> {
        let [ptr, offset] = args else { return None };
        let Value::Field(field) = self.read(ptr)? else {
            return None;
        };
        Some((field, self.read(offset)?))
    }

    fn comparison(&self, cond: &HirExpr) -> Option<(Value, BinOp, Value)> {
        let HirExprKind::BinOp(op, left, right) = &cond.kind else {
            return None;
        };
        Some(match op {
            BinOp::Gt => (self.read(right)?, BinOp::Lt, self.read(left)?),
            BinOp::Ge => (self.read(right)?, BinOp::Le, self.read(left)?),
            _ => (self.read(left)?, *op, self.read(right)?),
        })
    }

    fn bounded(&self, clauses: &[HirExpr], subject: Value, limit: Field, strict: bool) -> bool {
        let mut lower = false;
        let mut upper = false;
        let mut pending: Vec<_> = clauses.iter().collect();
        while let Some(expr) = pending.pop() {
            if let HirExprKind::BinOp(BinOp::And, left, right) = &expr.kind {
                pending.extend([left.as_ref(), right.as_ref()]);
            } else if let Some((left, op @ (BinOp::Le | BinOp::Lt), right)) = self.comparison(expr)
            {
                lower |= left == Value::Int(0) && right == subject;
                upper |=
                    left == subject && (!strict || op == BinOp::Lt) && right == Value::Field(limit);
            }
        }
        lower && upper
    }

    fn prefix_bounded(&self, count: Field, capacity: Field) -> bool {
        let mut specs = Self::new(self.owner, self.receiver);
        for var in &self.owner.locals {
            if let Some(field) = self.field(&var.name) {
                specs.locals.insert(var.id, Value::Field(field));
            } else if let Some(expr) = self
                .owner
                .models
                .iter()
                .find(|m| m.name == var.name && !m.is_ghost)
                .and_then(|m| m.expr.as_ref())
            {
                specs.bind(var.id, expr);
            }
        }
        specs.bounded(&self.owner.invariants, Value::Field(count), capacity, false)
    }
}

impl Element {
    pub(super) fn projects(&self, owner: &HirStruct, receiver: LocalId, getter: &HirFn) -> bool {
        if getter.ret_ty != self.ty {
            return false;
        }
        let Some(first) = getter.params.first() else {
            return false;
        };
        let mut values = Values::new(owner, receiver);
        if first.ownership == Ownership::Own {
            if self.count.is_some() || getter.params.len() != 1 {
                return false;
            }
            let mut taken: Option<LocalId> = None;
            for stmt in &getter.body {
                match &stmt.kind {
                    HirStmtKind::Let {
                        local,
                        value,
                        ownership: Ownership::Copy | Ownership::Own,
                        ..
                    } => {
                        if taken.is_none()
                            && matches!(
                                &value.kind,
                                HirExprKind::Call {
                                    target: HirCallTarget::Intrinsic(
                                        IntrinsicKind::MemTake,
                                        _,
                                        types
                                    ),
                                    args,
                                } if types == std::slice::from_ref(&self.ty)
                                    && value.ty == self.ty
                                    && values.address(args)
                                        == Some((self.pointer, Value::Int(0)))
                            )
                        {
                            taken = Some(*local);
                        } else if values.bind(*local, value).is_none() {
                            return false;
                        }
                    }
                    HirStmtKind::Expr(expr) if taken.is_some() => {
                        let HirExprKind::Call {
                            target: HirCallTarget::Intrinsic(IntrinsicKind::MemFree, _, _),
                            args,
                        } = &expr.kind
                        else {
                            return false;
                        };
                        if args.first().and_then(|arg| values.read(arg))
                            != Some(Value::Field(self.pointer))
                        {
                            return false;
                        }
                    }
                    HirStmtKind::FieldAssign {
                        root: HirVarRef::Local(id),
                        ..
                    } if taken.is_some() && *id == receiver => {}
                    HirStmtKind::Return(expr) => {
                        if taken.is_some() && local(expr) == taken {
                            return true;
                        }
                        let HirExprKind::Call {
                            target: HirCallTarget::Intrinsic(IntrinsicKind::MemTake, _, types),
                            args,
                        } = &expr.kind
                        else {
                            return false;
                        };
                        return taken.is_none()
                            && types == std::slice::from_ref(&self.ty)
                            && expr.ty == self.ty
                            && values.address(args) == Some((self.pointer, Value::Int(0)));
                    }
                    _ => return false,
                }
            }
            return false;
        }
        let offset = match (self.count, getter.params.as_slice()) {
            (None, [_]) => Value::Int(0),
            (Some(count), [_, index]) if index.ty == HirTy::I64 => {
                values.locals.insert(index.local, Value::Index);
                if !values.bounded(&getter.requires, Value::Index, count, true) {
                    return false;
                }
                Value::Offset(self.ty.clone())
            }
            _ => return false,
        };
        for stmt in &getter.body {
            match &stmt.kind {
                HirStmtKind::Let {
                    local,
                    value,
                    ownership: Ownership::Copy | Ownership::Own,
                    ..
                } => {
                    if values.bind(*local, value).is_none() {
                        return false;
                    }
                }
                HirStmtKind::Return(expr) => {
                    let HirExprKind::Call {
                        target: HirCallTarget::Intrinsic(IntrinsicKind::MemPlace, _, types),
                        args,
                    } = &expr.kind
                    else {
                        return false;
                    };
                    return types == std::slice::from_ref(&self.ty)
                        && expr.ty == self.ty
                        && values.address(args) == Some((self.pointer, offset));
                }
                _ => return false,
            }
        }
        false
    }
}

#[derive(Clone, Copy, Default)]
struct Context {
    nonzero: Option<Field>,
    iteration: Iteration,
}

#[derive(Clone, Copy, Default)]
enum Iteration {
    #[default]
    Once,
    Unranked,
    Ranked(LocalId, Field),
}

struct Cleanup<'a> {
    values: Values<'a>,
    taken: Option<Element>,
    released: bool,
}

pub(super) fn cleanup(owner: &HirStruct, drop: &HirDrop) -> Option<Element> {
    let mut proof = Cleanup {
        values: Values::new(owner, drop.self_local),
        taken: None,
        released: false,
    };
    proof.block(&drop.body, &HirPath::default(), Context::default())?;
    proof.taken.filter(|_| proof.released)
}

impl Cleanup<'_> {
    fn take(
        &mut self,
        ty: &HirTy,
        args: &[HirExpr],
        binding: HirPath,
        context: Context,
    ) -> Option<()> {
        if self.taken.is_some() {
            return None;
        }
        let (pointer, offset) = self.values.address(args)?;
        let count = match (context.iteration, offset) {
            (Iteration::Once, Value::Int(0)) if context.nonzero == Some(pointer) => None,
            (Iteration::Ranked(id, count), Value::Offset(width))
                if width == *ty
                    && pointer != count
                    && self.values.locals.get(&id) == Some(&Value::Index) =>
            {
                Some(count)
            }
            _ => return None,
        };
        self.taken = Some(Element {
            binding,
            ty: ty.clone(),
            pointer,
            count,
        });
        Some(())
    }

    fn release(&mut self, args: &[HirExpr], context: Context) -> Option<()> {
        let element = self.taken.as_ref()?;
        let (pointer, bytes) = self.values.address(args)?;
        if self.released
            || pointer != element.pointer
            || !matches!(context.iteration, Iteration::Once)
        {
            return None;
        }
        self.released = match (element.count, bytes) {
            (None, Value::Width(ty)) => ty == element.ty && context.nonzero == Some(pointer),
            (Some(count), Value::Bytes(capacity, ty)) => {
                ty == element.ty
                    && capacity != pointer
                    && capacity != count
                    && context.nonzero == Some(capacity)
                    && self.values.prefix_bounded(count, capacity)
            }
            _ => false,
        };
        self.released.then_some(())
    }

    fn iteration(
        &mut self,
        cond: &HirExpr,
        decreases: Option<&HirExpr>,
        context: Context,
    ) -> Option<Iteration> {
        if self.values.read(cond).is_some() && decreases.is_none() {
            return Some(Iteration::Unranked);
        }
        if !matches!(context.iteration, Iteration::Once)
            || context.nonzero.is_some()
            || self.taken.is_some()
        {
            return None;
        }
        let id = local(decreases?)?;
        let Value::Field(count) = self.values.locals.insert(id, Value::Remaining)? else {
            return None;
        };
        (self.values.comparison(cond)? == (Value::Int(0), BinOp::Lt, Value::Remaining))
            .then_some(Iteration::Ranked(id, count))
    }

    fn block(&mut self, body: &[HirStmt], parent: &HirPath, context: Context) -> Option<()> {
        for (i, stmt) in body.iter().enumerate() {
            let path = parent.child(i);
            match &stmt.kind {
                HirStmtKind::Let {
                    local,
                    ty,
                    value,
                    ownership: Ownership::Own | Ownership::Copy,
                    ..
                } if ty == &value.ty => match &value.kind {
                    HirExprKind::Call {
                        target: HirCallTarget::Intrinsic(IntrinsicKind::MemTake, _, types),
                        args,
                    } if types == std::slice::from_ref(ty) => self.take(ty, args, path, context)?,
                    _ => self.values.bind(*local, value)?,
                },
                HirStmtKind::Assign {
                    target: HirVarRef::Local(id),
                    value,
                    ..
                } if matches!(context.iteration, Iteration::Ranked(rank, _) if rank == *id)
                    && self.values.locals.get(id) == Some(&Value::Remaining)
                    && self.values.read(value)? == Value::Index =>
                {
                    self.values.locals.insert(*id, Value::Index);
                }
                HirStmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let (truth, nonzero) = match self.values.read(cond)? {
                        Value::Bool(b) => (b, context.nonzero),
                        Value::Guard(field, truth)
                            if matches!(context.iteration, Iteration::Once)
                                && context.nonzero.is_none() =>
                        {
                            (truth, Some(field))
                        }
                        _ => return None,
                    };
                    let branch = usize::from(!truth);
                    let arms = [then_body, else_body];
                    if !arms[1 - branch].is_empty() {
                        return None;
                    }
                    self.block(
                        arms[branch],
                        &path.child(branch),
                        Context { nonzero, ..context },
                    )?;
                }
                HirStmtKind::While {
                    test_prefix,
                    cond,
                    decreases,
                    body,
                    ..
                } if test_prefix.is_empty() => {
                    let iteration = self.iteration(cond, decreases.as_ref(), context)?;
                    self.block(
                        body,
                        &path.child(1),
                        Context {
                            iteration,
                            ..context
                        },
                    )?;
                    if let Iteration::Ranked(id, _) = iteration {
                        self.taken.as_ref()?.count?;
                        self.values.locals.remove(&id);
                    }
                }
                HirStmtKind::Expr(HirExpr {
                    kind:
                        HirExprKind::Call {
                            target: HirCallTarget::Intrinsic(IntrinsicKind::MemFree, _, _),
                            args,
                        },
                    ..
                }) => self.release(args, context)?,
                _ => return None,
            }
        }
        Some(())
    }
}

pub(super) fn indexed_address<'a>(
    owner: &'a HirStruct,
    drop: &HirDrop,
    getter: &HirFn,
) -> Option<&'a str> {
    let [receiver, index] = getter.params.as_slice() else {
        return None;
    };
    let element = cleanup(owner, drop)?;
    if getter.ret_ty != element.ty || index.ty != HirTy::I64 {
        return None;
    }
    let mut values = Values::new(owner, receiver.local);
    values.locals.insert(index.local, Value::Index);
    for stmt in &getter.body {
        match &stmt.kind {
            HirStmtKind::Let {
                local,
                value,
                ownership: Ownership::Copy,
                ..
            } => values.bind(*local, value)?,
            HirStmtKind::Return(HirExpr {
                kind:
                    HirExprKind::Call {
                        target: HirCallTarget::Intrinsic(IntrinsicKind::MemPlace, _, types),
                        args,
                    },
                ..
            }) if types == std::slice::from_ref(&element.ty)
                && values.address(args)?
                    == (element.pointer, Value::Offset(element.ty.clone())) =>
            {
                return Some(&owner.fields.get(element.count?)?.0);
            }
            _ => return None,
        }
    }
    None
}
