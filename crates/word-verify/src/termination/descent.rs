use crate::UnitCx;
use std::collections::BTreeSet;
use word_ast::ast::*;
use word_own::{ExitIndex, ExitKind};

const ALLOC: &str = "std-alloc";

impl UnitCx<'_, '_> {
    pub(crate) fn needs_recursion_measure(&self, f: &FnDecl, key: &str) -> bool {
        self.call_graph.is_recursive(key)
            && !f.effects.iter().any(|e| e == "diverge")
            && !self.has_structural_drop(f, key)
    }

    pub(crate) fn has_structural_drop(&self, f: &FnDecl, key: &str) -> bool {
        self.call_graph
            .implicit_drops
            .get(key)
            .is_some_and(|targets| self.structural_drop(f, key, targets))
    }

    fn structural_drop(&self, f: &FnDecl, key: &str, targets: &BTreeSet<String>) -> bool {
        let [receiver] = f.params.as_slice() else {
            return false;
        };
        if receiver.ownership != Ownership::Own
            || !self
                .cap_policy
                .sealed
                .get(ALLOC)
                .is_some_and(|s| s.contains("raw_mem"))
        {
            return false;
        }
        if f.body.is_empty() {
            let members = self
                .types
                .members(&f.crate_name, &receiver.ty)
                .into_iter()
                .filter_map(|ty| match ty {
                    Type::Struct(n) | Type::Enum(n) => Some(self.types.type_key(&f.crate_name, &n)),
                    _ => None,
                })
                .collect();
            return targets.is_subset(&members);
        }
        f.crate_name == ALLOC
            && targets.len() == 1
            && self
                .owned_element(f, key, receiver)
                .is_some_and(|element| targets.contains(&element))
    }

    fn owned_element(&self, f: &FnDecl, key: &str, receiver: &Param) -> Option<String> {
        let Type::Struct(name) = &receiver.ty else {
            return None;
        };
        let owner = self.types.struct_decl(ALLOC, name)?;
        let drop = self
            .drop_info
            .decl(self.items.generics.drop_types.get(key)?)?;
        let origin = owner.mono_origin.as_deref()?;
        if owner.crate_name != ALLOC
            || !owner.is_pub
            || !owner.is_opaque
            || owner.fields.iter().any(|(_, ty)| *ty != Type::I64)
            || drop.crate_name != ALLOC
            || drop.mono_origin != owner.mono_origin
            || drop.type_name != *name
        {
            return None;
        }
        let (stmt, index, path) = match origin {
            "std_alloc__Box" | "Box" => {
                let (take, path) = box_take(&f.body, &receiver.name)?;
                (take, None, path)
            }
            "std_alloc__RawBuf" | "RawBuf" => {
                let (take, index) = buffer_take(&f.body, &receiver.name)?;
                (
                    take,
                    Some(index),
                    word_own::HirPath::default().child(1).child(1).child(1),
                )
            }
            _ => return None,
        };
        let StmtKind::Let {
            value,
            ownership: Ownership::Own | Ownership::Copy,
            ..
        } = &stmt.kind
        else {
            return None;
        };
        let ExprKind::Call {
            callee,
            args,
            type_args,
        } = &value.kind
        else {
            return None;
        };
        let ([ptr, offset], [ty @ (Type::Struct(element) | Type::Enum(element))]) =
            (args.as_slice(), type_args.as_slice())
        else {
            return None;
        };
        if callee != "mem.take"
            || !field(ptr, &receiver.name, "ptr")
            || *name != format!("{origin}__{}", element.replace("::", "__"))
            || !element_offset(offset, index, ty)
        {
            return None;
        }
        let report = self.items.own.get(key)?;
        let binding = ExitIndex::new(f).at(&path);
        let plan = report.exits.get(&(binding.clone(), ExitKind::Scope))?;
        let [action] = plan.cleanup_lifo.as_slice() else {
            return None;
        };
        let target = self.types.type_key(ALLOC, element);
        (action.binding == binding && action.type_key == target && report.drops().len() == 1)
            .then_some(target)
    }
}

fn var(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Var(n) if n == name)
}

fn field(e: &Expr, receiver: &str, field: &str) -> bool {
    matches!(&e.kind, ExprKind::FieldAccess(base, n) if n == field && var(base, receiver))
}

fn box_take<'a>(body: &'a [Stmt], receiver: &str) -> Option<(&'a Stmt, word_own::HirPath)> {
    let StmtKind::If {
        cond, then_body, ..
    } = &body.first()?.kind
    else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Ne, ptr, zero) = &cond.kind else {
        return None;
    };
    if !field(ptr, receiver, "ptr") || !matches!(zero.kind, ExprKind::Int(0)) {
        return None;
    }
    let first = then_body.first()?;
    let path = word_own::HirPath::default().child(0).child(0).child(0);
    match &first.kind {
        StmtKind::If {
            cond, then_body, ..
        } if matches!(cond.kind, ExprKind::Bool(true)) => {
            Some((then_body.first()?, path.child(0).child(0)))
        }
        _ => Some((first, path)),
    }
}

fn buffer_take<'a>(body: &'a [Stmt], receiver: &str) -> Option<(&'a Stmt, &'a str)> {
    let [init, test, ..] = body else { return None };
    let StmtKind::Let { name, value, .. } = &init.kind else {
        return None;
    };
    let StmtKind::While {
        test_prefix,
        cond,
        decreases: Some(rank),
        body,
        ..
    } = &test.kind
    else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Gt, index, zero) = &cond.kind else {
        return None;
    };
    let [step, take] = body.as_slice() else {
        return None;
    };
    let StmtKind::Assign {
        name: dest,
        value: next,
    } = &step.kind
    else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Sub, prev, one) = &next.kind else {
        return None;
    };
    (field(value, receiver, "init")
        && test_prefix.is_empty()
        && var(index, name)
        && matches!(zero.kind, ExprKind::Int(0))
        && var(rank, name)
        && dest == name
        && var(prev, name)
        && matches!(one.kind, ExprKind::Int(1)))
    .then_some((take, name))
}

fn element_offset(offset: &Expr, index: Option<&str>, ty: &Type) -> bool {
    let Some(index) = index else {
        return matches!(offset.kind, ExprKind::Int(0));
    };
    let ExprKind::BinOp(BinOp::Mul, i, size) = &offset.kind else {
        return false;
    };
    var(i, index)
        && matches!(&size.kind, ExprKind::Call { callee, type_args, args }
        if callee == "mem.size_of" && type_args == std::slice::from_ref(ty) && args.is_empty())
}
