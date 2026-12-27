use super::vector::{binary, binding, distinct, field, int, primitive, var, written};
use super::Operation;
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::{BinOp, Expr, ExprKind, FnDecl, Ownership, Stmt, StmtKind, Type, UnOp};
use word_smt::LinExpr;

fn args(e: &Expr) -> Option<&[Expr]> {
    let ExprKind::Call { args, .. } = &e.kind else {
        return None;
    };
    Some(args)
}

fn result(s: &Stmt) -> Option<&Expr> {
    let StmtKind::Return(e) = &s.kind else {
        return None;
    };
    Some(e)
}

fn effect(s: &Stmt) -> Option<&Expr> {
    let StmtKind::Expr(e) = &s.kind else {
        return None;
    };
    Some(e)
}

fn branch(s: &Stmt) -> Option<(&Expr, &[Stmt])> {
    let StmtKind::If {
        cond,
        then_body,
        else_body,
    } = &s.kind
    else {
        return None;
    };
    else_body.is_empty().then_some((cond, then_body))
}

fn option(s: &Stmt, name: Option<&str>) -> Option<()> {
    let ExprKind::EnumVariant {
        variant, payload, ..
    } = &result(s)?.kind
    else {
        return None;
    };
    match (variant.as_str(), payload, name) {
        ("None", None, None) => Some(()),
        ("Some", Some(e), Some(v)) if var(e, v) => Some(()),
        _ => None,
    }
}

fn word(ty: &Type) -> bool {
    matches!(ty, Type::I64 | Type::U64)
}

fn offset(e: &Expr, locals: &HashMap<String, LinExpr>) -> Option<LinExpr> {
    match &e.kind {
        ExprKind::Var(_) | ExprKind::FieldAccess(..) => locals.get(&field_path(e)?).cloned(),
        ExprKind::Int(i) => Some(LinExpr::constant(i128::from(*i))),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } if callee == "mem.size_of"
            && args.is_empty()
            && matches!(type_args.as_slice(), [t] if word(t)) =>
        {
            Some(LinExpr::constant(8))
        }
        ExprKind::BinOp(op, a, b) => {
            let (x, y) = (offset(a, locals)?, offset(b, locals)?);
            match op {
                BinOp::Add => x.checked_add(&y),
                BinOp::Mul => x.checked_scale(y.as_const()?),
                BinOp::Div => Some(LinExpr::constant(x.as_const()?.checked_div(y.as_const()?)?)),
                _ => None,
            }
        }
        _ => None,
    }
}

struct Pairs<'a> {
    base: &'a str,
    locals: HashMap<String, LinExpr>,
}

impl<'a> Pairs<'a> {
    fn layout(f: &'a FnDecl, prefix: &[Stmt], index: String) -> Option<Self> {
        let base = &f.params.first()?.name;
        let mut locals = HashMap::from([(index, LinExpr::var("$row"))]);
        for stmt in prefix {
            let (name, value) = binding(stmt)?;
            if !distinct(f, &[name]) || locals.contains_key(name) {
                return None;
            }
            locals.insert(name.to_owned(), offset(value, &locals)?);
        }
        Some(Self { base, locals })
    }

    fn cell(&self, e: &Expr, op: &str, ty: &Type, column: i128, value: Option<&str>) -> Option<()> {
        let [ptr, at, tail @ ..] = primitive(e, op, std::slice::from_ref(ty))? else {
            return None;
        };
        let expected = LinExpr::var("$row")
            .checked_scale(16)?
            .checked_add(&LinExpr::constant(column))?;
        (field(ptr, self.base, "pairs")
            && offset(at, &self.locals)? == expected
            && match (tail, value) {
                ([], None) => true,
                ([v], Some(name)) => var(v, name),
                _ => false,
            })
        .then_some(())
    }
}

pub(super) fn preserves_pairs_on_resize(f: &FnDecl) -> Option<()> {
    let [buffer, capacity] = f.params.as_slice() else {
        return None;
    };
    let [width, bytes, check, resize, slots, update, done] = f.body.as_slice() else {
        return None;
    };
    let b = &buffer.name;
    let cap = &capacity.name;
    let (stride, size) = binding(width)?;
    let (total, byte_count) = binding(bytes)?;
    let row = offset(size, &HashMap::new())?;
    let (count, unit) = binary(byte_count, BinOp::Mul)?;
    let (limit, rejected) = branch(check)?;
    let (tested, max) = binary(limit, BinOp::Gt)?;
    let [failure] = rejected else { return None };
    let StmtKind::If {
        cond,
        then_body,
        else_body,
    } = &resize.kind
    else {
        return None;
    };
    let (allocated, zero) = binary(cond, BinOp::Gt)?;
    let ([free, grow], [create]) = (then_body.as_slice(), else_body.as_slice()) else {
        return None;
    };
    let [old_slots, old_slot_bytes] = primitive(effect(free)?, "mem.free", &[])? else {
        return None;
    };
    let (old_capacity, slot_width) = binary(old_slot_bytes, BinOp::Mul)?;
    let (growth, replace) = branch(grow)?;
    let (requested, previous) = binary(growth, BinOp::Gt)?;
    let [reallocate] = replace else { return None };
    let [ptr, old_bytes, new_bytes] =
        primitive(written(reallocate, b, "pairs")?, "mem.realloc", &[])?
    else {
        return None;
    };
    let (previous_cap, previous_stride) = binary(old_bytes, BinOp::Mul)?;
    let [initial] = primitive(written(create, b, "pairs")?, "mem.alloc", &[])? else {
        return None;
    };
    let [slot_bytes] = primitive(written(slots, b, "slots")?, "mem.alloc", &[])? else {
        return None;
    };
    let (new_cap, slot_size) = binary(slot_bytes, BinOp::Mul)?;
    (f.crate_name == "std-alloc"
        && buffer.ownership == Ownership::Inout
        && capacity.ownership == Ownership::Copy
        && capacity.ty == Type::I64
        && distinct(f, &[stride, total])
        && row.as_const() == Some(16)
        && var(count, cap)
        && var(unit, stride)
        && var(tested, total)
        && matches!(max.kind, ExprKind::Int(_))
        && matches!(result(failure)?.kind, ExprKind::Bool(false))
        && field(allocated, b, "cap")
        && int(zero, 0)
        && field(old_slots, b, "slots")
        && field(old_capacity, b, "cap")
        && int(slot_width, 5)
        && var(requested, cap)
        && field(previous, b, "cap")
        && field(ptr, b, "pairs")
        && field(previous_cap, b, "cap")
        && var(previous_stride, stride)
        && var(new_bytes, total)
        && var(initial, total)
        && var(new_cap, cap)
        && int(slot_size, 5)
        && var(written(update, b, "cap")?, cap)
        && matches!(result(done)?.kind, ExprKind::Bool(true)))
    .then_some(())
}

impl UnitCx<'_, '_> {
    pub(super) fn table_operation(&self, f: &FnDecl) -> Option<Operation> {
        let [m, k, rest @ ..] = f.params.as_slice() else {
            return None;
        };
        if f.crate_name != "std-collections"
            || !word(&k.ty)
            || f.ret_ownership != Ownership::Copy
            || !matches!(f.ret_ty, Type::Enum(_))
        {
            return None;
        }
        let [locate, test, a, b] = f.body.as_slice() else {
            return None;
        };
        let (i, search) = binding(locate)?;
        let [map, key] = args(search)? else {
            return None;
        };
        if !distinct(f, &[i]) || !var(map, &m.name) || !var(key, &k.name) {
            return None;
        }
        self.entry_search(&*self.resolve_call_sig(f, search)?)?;
        let (cond, then_body) = branch(test)?;
        let at = |op| binary(cond, op).is_some_and(|(x, y)| var(x, i) && int(y, 0));
        match (m.ownership, rest, then_body) {
            (Ownership::View, [], [empty]) if at(BinOp::Lt) => {
                option(empty, None)?;
                let (value, read) = binding(a)?;
                option(b, Some(value))?;
                let [table, row] = args(read)? else {
                    return None;
                };
                let get = self.resolve_call_sig(f, read)?;
                if !field(table, &m.name, "table") || !var(row, i) || !word(&get.ret_ty) {
                    return None;
                }
                self.entry_read(&get, 8)?;
                Some(Operation::Find)
            }
            (Ownership::Inout, [v], [replace, some]) if word(&v.ty) && at(BinOp::Ge) => {
                let (old, update) = binding(replace)?;
                option(some, Some(old))?;
                let [table, row, val] = args(update)? else {
                    return None;
                };
                if !field(table, &m.name, "table") || !var(row, i) || !var(val, &v.name) {
                    return None;
                }
                self.entry_replace(&*self.resolve_call_sig(f, update)?, &v.ty)?;
                let push = effect(a)?;
                let [target, hash, key, val] = args(push)? else {
                    return None;
                };
                if !var(target, &m.name)
                    || !var(key, &k.name)
                    || !var(val, &v.name)
                    || !self.frame_expr(f, hash, 0)
                {
                    return None;
                }
                self.entry_append(&*self.resolve_call_sig(f, push)?, &k.ty, &v.ty, 0)?;
                option(b, None)?;
                Some(Operation::Insert)
            }
            _ => None,
        }
    }

    fn entry_read(&self, f: &FnDecl, column: i128) -> Option<()> {
        let [_, index] = f.params.as_slice() else {
            return None;
        };
        let [prefix @ .., read] = f.body.as_slice() else {
            return None;
        };
        let op = if column == 0 { "mem.place" } else { "mem.copy" };
        if f.crate_name != "std-alloc" || !word(&f.ret_ty) {
            return None;
        }
        Pairs::layout(f, prefix, index.name.clone())?.cell(
            result(read)?,
            op,
            &f.ret_ty,
            column,
            None,
        )
    }

    fn entry_search(&self, f: &FnDecl) -> Option<()> {
        let [map, key] = f.params.as_slice() else {
            return None;
        };
        let [init, loop_stmt, miss] = f.body.as_slice() else {
            return None;
        };
        let (i, start) = binding(init)?;
        let StmtKind::While {
            test_prefix,
            cond,
            body,
            ..
        } = &loop_stmt.kind
        else {
            return None;
        };
        let (idx, len) = binary(cond, BinOp::Lt)?;
        let [test, inc] = body.as_slice() else {
            return None;
        };
        let (matches, hit) = branch(test)?;
        let [ret] = hit else { return None };
        let [query, load] = args(matches)? else {
            return None;
        };
        let [table, at] = args(load)? else {
            return None;
        };
        let eq = self.resolve_call_sig(f, matches)?;
        let [lhs, rhs] = eq.params.as_slice() else {
            return None;
        };
        let [cmp] = eq.body.as_slice() else {
            return None;
        };
        let (left, right) = binary(result(cmp)?, BinOp::Eq)?;
        let StmtKind::Assign { name, value } = &inc.kind else {
            return None;
        };
        let (before, one) = binary(value, BinOp::Add)?;
        self.entry_read(&*self.resolve_call_sig(f, load)?, 0)?;
        (distinct(f, &[i])
            && int(start, 0)
            && test_prefix.is_empty()
            && var(idx, i)
            && field_path(len)? == format!("{}.table.init", map.name)
            && var(query, &key.name)
            && field(table, &map.name, "table")
            && var(at, i)
            && var(left, &lhs.name)
            && var(right, &rhs.name)
            && var(result(ret)?, i)
            && name == i
            && var(before, i)
            && int(one, 1)
            && matches!(&result(miss)?.kind, ExprKind::UnOp(UnOp::Neg, n) if int(n,1)))
        .then_some(())
    }

    fn entry_replace(&self, f: &FnDecl, ty: &Type) -> Option<()> {
        let [_, index, value] = f.params.as_slice() else {
            return None;
        };
        let [prefix @ .., read, write, ret] = f.body.as_slice() else {
            return None;
        };
        let shape = Pairs::layout(f, prefix, index.name.clone())?;
        let (old, take) = binding(read)?;
        if f.crate_name != "std-alloc"
            || !distinct(f, &[old])
            || shape.locals.contains_key(old)
            || !var(result(ret)?, old)
        {
            return None;
        }
        shape.cell(take, "mem.take", ty, 8, None)?;
        shape.cell(effect(write)?, "mem.put", ty, 8, Some(&value.name))
    }

    fn entry_append(&self, f: &FnDecl, k: &Type, v: &Type, depth: usize) -> Option<()> {
        if depth > 8 {
            return None;
        }
        let [map, middle @ .., key, value] = f.params.as_slice() else {
            return None;
        };
        if map.ownership != Ownership::Inout || key.ty != *k || value.ty != *v {
            return None;
        }
        let [prefix @ .., end] = f.body.as_slice() else {
            return None;
        };
        if f.crate_name == "std-alloc" {
            let [layout @ .., put_key, put_value, update] = prefix else {
                return None;
            };
            let shape = Pairs::layout(f, layout, format!("{}.init", map.name))?;
            shape.cell(effect(put_key)?, "mem.put", k, 0, Some(&key.name))?;
            shape.cell(effect(put_value)?, "mem.put", v, 8, Some(&value.name))?;
            let next = offset(written(update, &map.name, "init")?, &shape.locals)?;
            return (next == LinExpr::var("$row").checked_add(&LinExpr::constant(1))?
                && self.frame_expr(f, effect(end)?, 0))
            .then_some(());
        }
        if middle.len() != 1 || !self.frame_stmts(f, prefix, 0, true) {
            return None;
        }
        let call = effect(end)?;
        let [target, metadata @ .., actual_key, actual_value] = args(call)? else {
            return None;
        };
        let next = self.resolve_call_sig(f, call)?;
        let valid = if next.crate_name == "std-alloc" {
            field(target, &map.name, "table")
        } else {
            var(target, &map.name)
        };
        if !valid
            || !var(actual_key, &key.name)
            || !var(actual_value, &value.name)
            || !metadata.iter().all(|e| self.frame_expr(f, e, 0))
        {
            return None;
        }
        self.entry_append(&next, k, v, depth + 1)
    }

    fn frame_expr(&self, f: &FnDecl, e: &Expr, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            let safe = match callee.as_str() {
                "rt.trap" | "mem.size_of" | "mem.alloc" | "mem.load_u8" | "mem.copy"
                | "mem.place" | "wrapping_mul" | "wrapping_add" | "wrapping_sub" | "min"
                | "max" => true,
                "mem.store_u8" | "mem.put" | "mem.free" => args.first().is_some_and(|dst| {
                    f.params
                        .first()
                        .is_some_and(|p| field(dst, &p.name, "slots"))
                }),
                _ => self.resolve_call_sig(f, e).is_some_and(|g| {
                    matches!(
                        g.crate_name.as_str(),
                        "std-alloc" | "std-collections" | "std-core"
                    ) && !g.body.is_empty()
                        && g.params.iter().all(|p| {
                            p.ownership != Ownership::Inout || matches!(p.ty, Type::Struct(_))
                        })
                        && (preserves_pairs_on_resize(&g).is_some()
                            || self.frame_stmts(&g, &g.body, depth + 1, false))
                }),
            };
            return safe && args.iter().all(|arg| self.frame_expr(f, arg, depth));
        }
        match &e.kind {
            ExprKind::Var(_) | ExprKind::Int(_) | ExprKind::Unit | ExprKind::Bool(_) => true,
            ExprKind::BinOp(..)
            | ExprKind::UnOp(..)
            | ExprKind::Cast(..)
            | ExprKind::FieldAccess(..) => crate::own::children(e)
                .iter()
                .all(|arg| self.frame_expr(f, arg, depth)),
            _ => false,
        }
    }

    fn frame_stmts(&self, f: &FnDecl, body: &[Stmt], depth: usize, prefix: bool) -> bool {
        let Some(root) = f.params.first() else {
            return false;
        };
        let safe = |e| self.frame_expr(f, e, depth);
        body.iter().all(|s| match &s.kind {
            StmtKind::Let {
                name,
                value,
                ownership: Ownership::Copy,
                ..
            }
            | StmtKind::Assign { name, value } => distinct(f, &[name]) && safe(value),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                safe(cond)
                    && self.frame_stmts(f, then_body, depth, prefix)
                    && self.frame_stmts(f, else_body, depth, prefix)
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => test_prefix.is_empty() && safe(cond) && self.frame_stmts(f, body, depth, prefix),
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } if *target == root.name => {
                matches!(fields.as_slice(), [name] if name == "used") && safe(value)
            }
            StmtKind::Expr(e) => safe(e),
            StmtKind::Return(e) if !prefix => safe(e),
            _ => false,
        })
    }
}
