use std::collections::{HashMap, HashSet};

use word_ast::{DropInfo, Expr, ExprKind, Ownership, Program, Stmt, StmtKind, Type};

#[derive(Default)]
struct Receivers {
    proofs: HashSet<String>,
    owners: HashMap<String, Type>,
    views: HashMap<String, usize>,
    next: usize,
}

pub(crate) fn bind(program: &mut Program) {
    let mut pass = Receivers::default();
    let mut ambiguous = HashSet::new();
    let mut names = HashSet::new();
    let drops = DropInfo::new(program);
    for f in &program.functions {
        if !names.insert(f.name.as_str()) {
            ambiguous.insert(f.name.clone());
        }
        if f.is_proof() {
            pass.proofs.insert(f.name.clone());
            pass.proofs
                .insert(word_hir::canonical_key(&f.crate_name, &f.name));
            continue;
        }
        let owner = !matches!(f.ret_ownership, Ownership::Inout | Ownership::View)
            && drops.needs_drop(&f.ret_ty);
        let string_helper = matches!(
            f.name.as_str(),
            "std_collections__string_concat"
                | "std_collections__string_concat_bytes"
                | "std_collections__string_as_slice"
                | "string_concat"
                | "string_concat_bytes"
                | "string_as_slice"
        );
        let views = if f.method_name.is_some() || string_helper {
            f.params
                .iter()
                .take(if string_helper { 2 } else { 1 })
                .take_while(|p| p.ownership == Ownership::View)
                .count()
        } else {
            0
        };
        for name in [
            f.name.clone(),
            word_hir::canonical_key(&f.crate_name, &f.name),
        ] {
            if owner {
                pass.owners.insert(
                    name.clone(),
                    if f.ret_ty.contains_generic() {
                        Type::Infer
                    } else {
                        f.ret_ty.clone()
                    },
                );
            }
            if views != 0 {
                pass.views.insert(name, views);
            }
        }
    }
    for name in ambiguous {
        pass.owners.remove(&name);
        pass.views.remove(&name);
    }
    if pass.owners.is_empty() || pass.views.is_empty() {
        return;
    }
    for f in &mut program.functions {
        if !f.is_proof() {
            pass.block(&mut f.body);
        }
    }
    for d in &mut program.drops {
        pass.block(&mut d.body);
    }
}

impl Receivers {
    fn block(&mut self, body: &mut Vec<Stmt>) {
        let mut out = Vec::with_capacity(body.len());
        for mut stmt in std::mem::take(body) {
            match &mut stmt.kind {
                StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Expr(value)
                | StmtKind::Return(value) => self.expr(value, &mut out),
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, &mut out);
                    self.block(then_body);
                    self.block(else_body);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.block(test_prefix);
                    self.expr(cond, test_prefix);
                    self.block(body);
                }
                StmtKind::LetMatch {
                    scrutinee, arms, ..
                }
                | StmtKind::Match { scrutinee, arms } => {
                    self.expr(scrutinee, &mut out);
                    for arm in arms {
                        self.block(&mut arm.body);
                    }
                }
                StmtKind::IndexAssign { index, .. } => self.expr(index, &mut out),
                StmtKind::PlaceAssign { target, .. } => self.expr(target, &mut out),
                _ => {}
            }
            out.push(stmt);
        }
        *body = out;
    }

    fn expr(&mut self, mut e: &mut Expr, out: &mut Vec<Stmt>) {
        let (callee, args) = loop {
            match &mut e.kind {
                ExprKind::FieldAccess(base, _)
                | ExprKind::Index(base, _)
                | ExprKind::BinOp(_, base, _)
                | ExprKind::Cast(base, _)
                | ExprKind::UnOp(_, base) => e = base,
                ExprKind::Call { callee, args, .. } => break (callee, args),
                _ => return,
            }
        };
        if callee == "assert" || self.proofs.contains(callee) {
            return;
        }
        let views = self.views.get(callee).copied().unwrap_or(0);
        for (i, arg) in args.iter_mut().take(views.max(1)).enumerate() {
            self.expr(arg, out);
            if i >= views {
                break;
            }
            let ExprKind::Call { callee, .. } = &arg.kind else {
                if matches!(arg.kind, ExprKind::Var(_)) {
                    continue;
                }
                break;
            };
            let Some(ty) = self.owners.get(callee).cloned() else {
                break;
            };
            let name = format!("$receiver_{}", self.next);
            self.next += 1;
            let span = arg.span;
            let value = std::mem::replace(
                arg,
                Expr {
                    kind: ExprKind::Var(name.clone()),
                    span,
                },
            );
            out.push(Stmt {
                kind: StmtKind::Let {
                    name,
                    ownership: Ownership::Own,
                    ty,
                    refinement: None,
                    value,
                },
                span,
            });
        }
    }
}
