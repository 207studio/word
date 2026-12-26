use super::*;
use crate::hir_types::HirBodies;
use std::collections::BTreeMap;
use word_hir::{HirCallTarget, IntrinsicKind as HirIntrinsic};
use word_ir::ir::IntrinsicKind;
use word_ir::layout::TypeLayouts;

pub(crate) enum DropBody<'a> {
    Declared(&'a DropDecl, &'a BodyTypes<'a>),
    Members,
    Chain(Chain),
}

fn receiver_ptr(expr: &Expr, receiver: &str) -> bool {
    matches!(&expr.kind, ExprKind::FieldAccess(base, field)
        if field == "ptr" && matches!(&base.kind, ExprKind::Var(name) if name == receiver))
}

fn guarded<'a, 'p>(stmt: &'a Stmt<'p>) -> Option<(&'a Expr<'p>, &'a [Stmt<'p>])> {
    match &stmt.kind {
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } if else_body.is_empty() => Some((cond, then_body)),
        _ => None,
    }
}

fn intrinsic_args<'a, 'p>(
    types: &BodyTypes,
    expr: &'a Expr<'p>,
    expected: HirIntrinsic,
    params: &[Type],
) -> Option<&'a [Expr<'p>]> {
    let HirCallTarget::Intrinsic(kind, name, _) = types.target(expr)? else {
        return None;
    };
    match &expr.kind {
        ExprKind::Call {
            callee,
            args,
            type_args,
        } if *kind == expected && name == callee && type_args == params => Some(args),
        _ => None,
    }
}

fn box_element(decl: &DropDecl, types: &BodyTypes, layouts: &TypeLayouts) -> Option<Type> {
    let owner = layouts.struct_decls.get(&decl.type_name)?;
    if decl.crate_name != "std-alloc"
        || owner.crate_name != decl.crate_name
        || !owner.is_pub
        || !owner.is_opaque
        || owner.mono_origin != decl.mono_origin
        || !matches!(decl.mono_origin.as_deref(), Some("Box" | "std_alloc__Box"))
        || !matches!(owner.fields.as_slice(), [(field, Type::I64)] if field == "ptr")
    {
        return None;
    }
    let [guard] = types.body.as_slice() else {
        return None;
    };
    let (test, [scope, free]) = guarded(guard)? else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Ne, ptr, zero) = &test.kind else {
        return None;
    };
    let (always, [take]) = guarded(scope)? else {
        return None;
    };
    let StmtKind::Let {
        value,
        ownership: Ownership::Own | Ownership::Copy,
        ..
    } = &take.kind
    else {
        return None;
    };
    let StmtKind::Expr(free) = &free.kind else {
        return None;
    };
    let ty = types.local_ty(take)?;
    let params = std::slice::from_ref(&ty);
    let [src, off] = intrinsic_args(types, value, HirIntrinsic::MemTake, params)? else {
        return None;
    };
    let [dst, size] = intrinsic_args(types, free, HirIntrinsic::MemFree, &[])? else {
        return None;
    };
    let [] = intrinsic_args(types, size, HirIntrinsic::MemSizeOf, params)? else {
        return None;
    };
    (receiver_ptr(ptr, &decl.self_name)
        && matches!(zero.kind, ExprKind::Int(0))
        && matches!(always.kind, ExprKind::Bool(true))
        && receiver_ptr(src, &decl.self_name)
        && matches!(off.kind, ExprKind::Int(0))
        && receiver_ptr(dst, &decl.self_name))
    .then_some(ty)
}

pub(crate) fn box_elements(
    program: &Program,
    bodies: &HirBodies,
    layouts: &TypeLayouts,
) -> BTreeMap<Type, Type> {
    program
        .drops
        .iter()
        .zip(&bodies.drops)
        .filter_map(|(decl, types)| {
            let ty = box_element(decl, types, layouts)?;
            Some((ty, Type::Struct(decl.type_name.clone())))
        })
        .collect()
}

type Field = (i32, Type);

struct Members {
    fields: Vec<Field>,
    index: usize,
}

impl Members {
    fn split(&self) -> (&[Field], &Field, &[Field]) {
        let (before, rest) = self.fields.split_at(self.index);
        (before, &rest[0], &rest[1..])
    }
}

fn fields(ctx: &ModuleLowerCtx, ty: &Type, base: i32) -> Vec<Field> {
    if let Type::Struct(name) = ty {
        if let Some(layout) = ctx
            .layouts
            .structs
            .get(name)
            .filter(|_| ctx.drops.decl(name).is_none())
        {
            return layout
                .fields
                .iter()
                .filter(|(_, _, t)| ctx.drops.needs_drop(t))
                .map(|(_, offset, t)| (base + offset, t.clone()))
                .collect();
        }
    }
    vec![(base, ty.clone())]
}

pub(crate) struct Chain {
    outer: Members,
    disc: i64,
    inner: Members,
}

impl DropBody<'_> {
    pub(crate) fn implicit(ctx: &ModuleLowerCtx, ty: &Type, boxed: Option<&Type>) -> Self {
        let Some(boxed) = boxed else {
            return Self::Members;
        };
        let outer = fields(ctx, ty, 0);
        let mut found = None;
        for (i, (offset, field)) in outer.iter().enumerate() {
            let Type::Enum(name) = field else { continue };
            if ctx.drops.decl(name).is_some() {
                continue;
            }
            let Some(layout) = ctx.layouts.enums.get(name) else {
                continue;
            };
            for (disc, payload) in layout.variants.values() {
                let Some(payload) = payload else { continue };
                let inner = fields(ctx, payload, offset + layout.payload_offset);
                let mut links = inner
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, member))| member == boxed);
                let Some((index, _)) = links.next() else {
                    continue;
                };
                if found.is_some() || links.next().is_some() {
                    return Self::Members;
                }
                found = Some((
                    i,
                    *disc,
                    Members {
                        fields: inner,
                        index,
                    },
                ));
            }
        }
        match found {
            Some((index, disc, inner)) => Self::Chain(Chain {
                outer: Members {
                    fields: outer,
                    index,
                },
                disc,
                inner,
            }),
            None => Self::Members,
        }
    }
}

fn drop_fields(ctx: &mut FnLowerCtx, node: ValueId, fields: &[Field]) -> Result<(), String> {
    for (offset, ty) in fields {
        let addr = ctx.add_const_offset(node, *offset);
        ctx.emit_drop(addr, ty)?;
    }
    Ok(())
}

impl Chain {
    pub(super) fn emit(self, ctx: &mut FnLowerCtx, root: ValueId, size: i32) -> Result<(), String> {
        let (prefix, (offset, tag_ty), suffix) = self.outer.split();
        let (before, (link, _), after) = self.inner.split();
        let null = ctx.emit_const_int(0, IrType::Ptr);
        let bytes = ctx.emit_const_int(i64::from(size), IrType::I64);
        let (visit, pair) = ctx.new_block_with_params(&[IrType::Ptr; 2]);
        let (node, parent) = (pair[0], pair[1]);
        let active = ctx.new_block();
        let terminal = ctx.new_block();
        let (resume, returning) = ctx.new_block_with_params(&[IrType::Ptr]);
        let (finish, done) = ctx.new_block_with_params(&[IrType::Ptr; 2]);
        let release = ctx.new_block();
        let exit = ctx.new_block();
        ctx.terminate(Terminator::Jump {
            target: visit,
            args: vec![root, null],
        });
        ctx.switch_to(visit);
        drop_fields(ctx, node, prefix)?;
        let tag_ptr = ctx.add_const_offset(node, *offset);
        let tag = ctx.load_enum_tag(tag_ptr);
        let disc = ctx.emit_const_int(self.disc, IrType::I64);
        let cond = ctx.emit_binop(IrBinOp::Eq, tag, disc, IrType::Bool);
        ctx.terminate(Terminator::Branch {
            cond,
            then_bb: active,
            then_args: vec![],
            else_bb: terminal,
            else_args: vec![],
        });

        ctx.switch_to(terminal);
        ctx.emit_member_drops(tag_ptr, tag_ty, Some(self.disc))?;
        ctx.terminate(Terminator::Jump {
            target: finish,
            args: vec![node, parent],
        });

        ctx.switch_to(active);
        drop_fields(ctx, node, before)?;
        let next = ctx.emit_load(node, *link, MemWidth::I64, IrType::Ptr);
        ctx.emit_store(node, *link, parent, MemWidth::I64);
        let cond = ctx.emit_binop(IrBinOp::Ne, next, null, IrType::Bool);
        ctx.terminate(Terminator::Branch {
            cond,
            then_bb: visit,
            then_args: vec![next, node],
            else_bb: resume,
            else_args: vec![node],
        });

        ctx.switch_to(resume);
        let node = returning[0];
        let parent = ctx.emit_load(node, *link, MemWidth::I64, IrType::Ptr);
        drop_fields(ctx, node, after)?;
        ctx.terminate(Terminator::Jump {
            target: finish,
            args: vec![node, parent],
        });

        ctx.switch_to(finish);
        let (node, parent) = (done[0], done[1]);
        drop_fields(ctx, node, suffix)?;
        let cond = ctx.emit_binop(IrBinOp::Ne, parent, null, IrType::Bool);
        ctx.terminate(Terminator::Branch {
            cond,
            then_bb: release,
            then_args: vec![],
            else_bb: exit,
            else_args: vec![],
        });
        ctx.switch_to(release);
        ctx.emit_intrinsic(IntrinsicKind::MemFree, vec![node, bytes], None, None);
        ctx.terminate(Terminator::Jump {
            target: resume,
            args: vec![parent],
        });
        ctx.switch_to(exit);
        Ok(())
    }
}
