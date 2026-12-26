use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;
use word_own::{analyze, children, TypeTable};

use crate::items::{child_blocks, for_each_stmt_expr, type_key};

struct Definition<'a> {
    key: String,
    crate_name: &'a str,
    params: &'a [String],
    members: Vec<&'a Type>,
}

pub(crate) struct DropReach<'t, 'a> {
    table: &'t TypeTable<'a>,
    glue: BTreeSet<String>,
    dropped_params: BTreeMap<String, BTreeSet<usize>>,
}

impl<'t, 'a> DropReach<'t, 'a> {
    pub(crate) fn new(
        program: &'a Program,
        table: &'t TypeTable<'a>,
        glue: BTreeSet<String>,
    ) -> Self {
        let mut reach = DropReach {
            table,
            glue,
            dropped_params: BTreeMap::new(),
        };
        for d in &program.drops {
            let mut named = BTreeSet::new();
            for_each_type(&d.body, &mut |ty| named_params(ty, &mut named));
            let indices = positions(&d.type_params, &named);
            let key = table.type_key(&d.crate_name, &d.type_name);
            reach.dropped_params.entry(key).or_default().extend(indices);
        }
        let definitions = definitions(program);
        let mut users: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        for (i, d) in definitions.iter().enumerate() {
            for ty in &d.members {
                reach.generic_keys(d.crate_name, ty, &mut |key| {
                    users.entry(key).or_default().insert(i);
                });
            }
        }
        let mut pending: BTreeSet<usize> = (0..definitions.len()).collect();
        while let Some(i) = pending.pop_first() {
            let d = &definitions[i];
            let mut named = BTreeSet::new();
            for ty in &d.members {
                reach.exposed_params(d.crate_name, ty, &mut named);
            }
            let known = reach.dropped_params.entry(d.key.clone()).or_default();
            let before = known.len();
            known.extend(positions(d.params, &named));
            if known.len() > before {
                pending.extend(users.get(&d.key).into_iter().flatten().copied());
            }
        }
        reach
    }

    fn generic_keys(&self, crate_name: &str, ty: &Type, visit: &mut dyn FnMut(String)) {
        match ty {
            Type::Array(e, _) | Type::NamedArray(e, _) => self.generic_keys(crate_name, e, visit),
            Type::Generic { name, args } => {
                visit(self.table.type_key(crate_name, name));
                args.iter()
                    .for_each(|a| self.generic_keys(crate_name, a, visit));
            }
            _ => {}
        }
    }

    fn dropped_args<'x>(&self, key: &str, args: &'x [Type]) -> Vec<&'x Type> {
        let dropped = self.dropped_params.get(key);
        dropped
            .into_iter()
            .flatten()
            .filter_map(|i| args.get(*i))
            .collect()
    }

    fn exposed_params(&self, crate_name: &str, ty: &Type, out: &mut BTreeSet<String>) {
        match ty {
            Type::TypeParam(p) => {
                out.insert(p.clone());
            }
            Type::Array(e, _) | Type::NamedArray(e, _) => self.exposed_params(crate_name, e, out),
            Type::Generic { name, args } => {
                let key = self.table.type_key(crate_name, name);
                for arg in self.dropped_args(&key, args) {
                    self.exposed_params(crate_name, arg, out);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn targets(&self, crate_name: &str, ty: &Type, out: &mut BTreeSet<String>) {
        let (name, args): (&str, &[Type]) = match ty {
            Type::Array(e, _) | Type::NamedArray(e, _) => return self.targets(crate_name, e, out),
            Type::Struct(n) | Type::Enum(n) => (n, &[]),
            Type::Generic { name, args } => (name, args),
            _ => return,
        };
        let key = self.table.type_key(crate_name, name);
        for arg in self.dropped_args(&key, args) {
            self.targets(crate_name, arg, out);
        }
        if self.glue.contains(&key) {
            out.insert(key);
        }
    }

    pub(crate) fn argument_targets(
        &self,
        f: &FnDecl,
        self_name: Option<&str>,
        drops: &[(String, Span)],
    ) -> BTreeSet<String> {
        let wanted: BTreeSet<&str> = drops
            .iter()
            .map(|(key, _)| key.as_str())
            .filter(|key| self.dropped_params.get(*key).is_some_and(|p| !p.is_empty()))
            .collect();
        let mut out = BTreeSet::new();
        if wanted.is_empty() {
            return out;
        }
        let mut pending: Vec<(String, Type, bool)> = Vec::new();
        let mut declared: Vec<Type> = f.params.iter().map(|p| p.ty.clone()).collect();
        for_each_let_type(&f.body, &mut |ty| declared.push(ty.clone()));
        let mut examined = BTreeSet::new();
        for mut ty in declared {
            while let Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) = ty {
                ty = *e;
            }
            let Type::Generic { name, args } = &ty else {
                pending.push((f.crate_name.clone(), ty, false));
                continue;
            };
            let key = self.table.type_key(&f.crate_name, name);
            if wanted.contains(key.as_str())
                && examined.insert(ty.display())
                && self.drops_instance(f, self_name, &key, drops, &ty)
            {
                for arg in self.dropped_args(&key, args) {
                    self.targets(&f.crate_name, arg, &mut out);
                }
            }
            pending.extend(
                args.iter()
                    .map(|a| (f.crate_name.clone(), a.clone(), false)),
            );
            pending.push((f.crate_name.clone(), Type::Struct(name.clone()), false));
        }
        for_each_expr(&f.body, &mut |e| {
            expr_types(e, &mut |ty| {
                pending.push((f.crate_name.clone(), ty.clone(), false))
            });
            if let ExprKind::Call { callee, .. } = &e.kind {
                if let Some(sig) = self.table.sig(&f.crate_name, callee) {
                    pending.push((f.crate_name.clone(), sig.ret_ty.clone(), true));
                }
            }
        });
        let mut pool = BTreeSet::new();
        let mut open = false;
        let mut expanded = BTreeSet::new();
        while let Some((crate_name, ty, foreign)) = pending.pop() {
            let (name, args): (&str, &[Type]) = match &ty {
                Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => {
                    pending.push((crate_name, (**e).clone(), foreign));
                    continue;
                }
                Type::Struct(n) | Type::Enum(n) => (n, &[]),
                Type::Generic { name, args } => (name, args),
                _ => continue,
            };
            self.targets(&crate_name, &ty, &mut pool);
            let key = self.table.type_key(&crate_name, name);
            if wanted.contains(key.as_str()) {
                for arg in self.dropped_args(&key, args) {
                    self.targets(&crate_name, arg, &mut out);
                    let mut params = BTreeSet::new();
                    self.exposed_params(&crate_name, arg, &mut params);
                    open |= foreign && !params.is_empty();
                }
            }
            pending.extend(
                args.iter()
                    .map(|a| (crate_name.clone(), a.clone(), foreign)),
            );
            if expanded.insert(key) {
                let owner = match (
                    self.table.struct_decl(&crate_name, name),
                    self.table.enum_decl(&crate_name, name),
                ) {
                    (Some(s), _) => s.crate_name.clone(),
                    (None, Some(e)) => e.crate_name.clone(),
                    (None, None) => continue,
                };
                let members = self
                    .table
                    .members(&crate_name, &Type::Struct(name.to_string()));
                pending.extend(members.into_iter().map(|m| (owner.clone(), m, true)));
            }
        }
        if open {
            out.extend(pool);
        }
        out
    }

    fn drops_instance(
        &self,
        f: &FnDecl,
        self_name: Option<&str>,
        key: &str,
        drops: &[(String, Span)],
        instance: &Type,
    ) -> bool {
        let count = |drops: &[(String, Span)]| drops.iter().filter(|(k, _)| k == key).count();
        let mut without = f.clone();
        without
            .params
            .iter_mut()
            .for_each(|p| erase(&mut p.ty, instance));
        erase_lets(&mut without.body, instance);
        count(&analyze(self.table, &without, self_name).drops) < count(drops)
    }
}

fn erase(ty: &mut Type, instance: &Type) {
    if ty == instance {
        *ty = Type::Bool;
    } else if let Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) = ty {
        erase(e, instance);
    }
}

fn erase_lets(stmts: &mut [Stmt], instance: &Type) {
    for s in stmts {
        match &mut s.kind {
            StmtKind::Let { ty, .. } => erase(ty, instance),
            StmtKind::LetMatch { ty, arms, .. } => {
                erase(ty, instance);
                arms.iter_mut()
                    .for_each(|a| erase_lets(&mut a.body, instance));
            }
            StmtKind::Match { arms, .. } => arms
                .iter_mut()
                .for_each(|a| erase_lets(&mut a.body, instance)),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                erase_lets(then_body, instance);
                erase_lets(else_body, instance);
            }
            StmtKind::While { body, .. } => erase_lets(body, instance),
            _ => {}
        }
    }
}

fn definitions(program: &Program) -> Vec<Definition<'_>> {
    let structs = program.structs.iter().map(|s| Definition {
        key: type_key(&s.crate_name, &s.name),
        crate_name: &s.crate_name,
        params: &s.type_params,
        members: s.fields.iter().map(|(_, t)| t).collect(),
    });
    let enums = program.enums.iter().map(|e| Definition {
        key: type_key(&e.crate_name, &e.name),
        crate_name: &e.crate_name,
        params: &e.type_params,
        members: e
            .variants
            .iter()
            .filter_map(|v| v.payload.as_ref())
            .collect(),
    });
    structs
        .chain(enums)
        .filter(|d| !d.params.is_empty())
        .collect()
}

fn positions(params: &[String], named: &BTreeSet<String>) -> Vec<usize> {
    (0..params.len())
        .filter(|i| named.contains(&params[*i]))
        .collect()
}

fn named_params(ty: &Type, out: &mut BTreeSet<String>) {
    match ty {
        Type::TypeParam(p) => {
            out.insert(p.clone());
        }
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => named_params(e, out),
        Type::Generic { args, .. } => args.iter().for_each(|a| named_params(a, out)),
        _ => {}
    }
}

fn for_each_expr<'e>(stmts: &'e [Stmt], visit: &mut dyn FnMut(&'e Expr)) {
    for s in stmts {
        let mut pending: Vec<&'e Expr> = Vec::new();
        for_each_stmt_expr(s, &mut |e| pending.push(e));
        while let Some(e) = pending.pop() {
            visit(e);
            pending.extend(children(e));
        }
        for block in child_blocks(s) {
            for_each_expr(block, visit);
        }
    }
}

fn for_each_type(stmts: &[Stmt], visit: &mut dyn FnMut(&Type)) {
    for_each_let_type(stmts, visit);
    for_each_expr(stmts, &mut |e| expr_types(e, visit));
}

fn expr_types(e: &Expr, visit: &mut dyn FnMut(&Type)) {
    match &e.kind {
        ExprKind::Call {
            callee, type_args, ..
        } if callee != "mem.size_of" => type_args.iter().for_each(visit),
        ExprKind::StructLit {
            name, type_args, ..
        }
        | ExprKind::EnumVariant {
            enum_name: name,
            type_args,
            ..
        } => visit(&Type::Generic {
            name: name.clone(),
            args: type_args.clone(),
        }),
        _ => {}
    }
}

fn for_each_let_type(stmts: &[Stmt], visit: &mut dyn FnMut(&Type)) {
    for s in stmts {
        if let StmtKind::Let { ty, .. } | StmtKind::LetMatch { ty, .. } = &s.kind {
            visit(ty);
        }
        for block in child_blocks(s) {
            for_each_let_type(block, visit);
        }
    }
}
